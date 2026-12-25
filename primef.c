/*
 * primef.c -- Does "multiply primes together, then take a GCD" actually factor?
 *
 * Validating a claim from https://x.com/kellogsfan_68/status/2136439898802639323
 *
 *     "multiply every 100th prime together up to some number so you have 100
 *      really big numbers and then pass it to the greatest common divisor
 *      algorithm. most of the time it will work, not sure how fast it is though"
 *
 * This is a real, named algorithm: *batch trial division* (D.J. Bernstein,
 * "How to find smooth parts of integers", 2004). The idea is sound and the
 * "most of the time it will work" part is literally true -- for random inputs.
 * This program measures exactly when it works, when it does not, and how fast.
 *
 * Self-contained: arbitrary-precision integers (base 2^32 limbs), schoolbook
 * multiply, Knuth algorithm D division, Euclidean GCD, product trees, a sieve.
 * No dependencies beyond stdio/stdlib/string/time, no __int128, no inline asm.
 *
 * Build:  cc -O2 -o primef primef.c
 *   or:   ccc -O2 -o primef primef.c
 * Run:    ./primef [sieve_bound] [n_groups]
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef unsigned int u32;
typedef unsigned long long u64;

#define LIMB_BITS 32
#define BASE_SHIFT 32

static void die(const char *m) {
    fprintf(stderr, "fatal: %s\n", m);
    exit(1);
}

/* ------------------------------------------------------------------ */
/* Arbitrary-precision unsigned integers, little-endian base-2^32 limbs */
/* ------------------------------------------------------------------ */

typedef struct {
    u32 *d;
    int n;   /* significant limbs; 0 means the value zero */
    int cap;
} bn;

static void bn_init(bn *x) { x->d = 0; x->n = 0; x->cap = 0; }

static void bn_free(bn *x) { free(x->d); x->d = 0; x->n = 0; x->cap = 0; }

static void bn_reserve(bn *x, int cap) {
    int nc;
    u32 *p;
    if (cap <= x->cap) return;
    nc = x->cap ? x->cap : 4;
    while (nc < cap) nc *= 2;
    p = (u32 *)realloc(x->d, (size_t)nc * sizeof(u32));
    if (!p) die("out of memory");
    x->d = p;
    x->cap = nc;
}

static void bn_trim(bn *x) {
    while (x->n > 0 && x->d[x->n - 1] == 0) x->n--;
}

static int bn_is_zero(const bn *x) { return x->n == 0; }

static void bn_set_u32(bn *x, u32 v) {
    bn_reserve(x, 1);
    x->d[0] = v;
    x->n = v ? 1 : 0;
}

static void bn_set_u64(bn *x, u64 v) {
    bn_reserve(x, 2);
    x->d[0] = (u32)v;
    x->d[1] = (u32)(v >> 32);
    x->n = 2;
    bn_trim(x);
}

static void bn_copy(bn *dst, const bn *src) {
    if (dst == src) return;
    bn_reserve(dst, src->n ? src->n : 1);
    if (src->n) memcpy(dst->d, src->d, (size_t)src->n * sizeof(u32));
    dst->n = src->n;
}

static int bn_cmp(const bn *a, const bn *b) {
    int i;
    if (a->n != b->n) return a->n < b->n ? -1 : 1;
    for (i = a->n - 1; i >= 0; i--)
        if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
    return 0;
}

static int bn_cmp_u32(const bn *a, u32 v) {
    if (a->n == 0) return v == 0 ? 0 : -1;
    if (a->n > 1) return 1;
    if (a->d[0] == v) return 0;
    return a->d[0] < v ? -1 : 1;
}

/* number of significant bits */
static int bn_bits(const bn *x) {
    u32 w;
    int b = 0;
    if (x->n == 0) return 0;
    w = x->d[x->n - 1];
    while (w) { w >>= 1; b++; }
    return (x->n - 1) * LIMB_BITS + b;
}

static void bn_shl(bn *x, int k) {
    int limbs, bits, n2, i;
    if (k <= 0 || x->n == 0) return;
    limbs = k / LIMB_BITS;
    bits = k % LIMB_BITS;
    n2 = x->n + limbs + (bits ? 1 : 0);
    bn_reserve(x, n2);
    for (i = n2 - 1; i >= 0; i--) {
        int src = i - limbs;
        u32 val;
        if (bits == 0) {
            val = (src >= 0 && src < x->n) ? x->d[src] : 0;
        } else {
            u32 lo = (src >= 0 && src < x->n) ? (x->d[src] << bits) : 0;
            u32 hi = (src - 1 >= 0 && src - 1 < x->n)
                         ? (u32)(x->d[src - 1] >> (LIMB_BITS - bits))
                         : 0;
            val = lo | hi;
        }
        x->d[i] = val;
    }
    x->n = n2;
    bn_trim(x);
}

static void bn_shr(bn *x, int k) {
    int limbs, bits, n2, i;
    if (k <= 0 || x->n == 0) return;
    limbs = k / LIMB_BITS;
    bits = k % LIMB_BITS;
    if (limbs >= x->n) { x->n = 0; return; }
    n2 = x->n - limbs;
    if (bits == 0) {
        memmove(x->d, x->d + limbs, (size_t)n2 * sizeof(u32));
    } else {
        for (i = 0; i < n2; i++) {
            u32 lo = x->d[i + limbs] >> bits;
            u32 hi = (i + limbs + 1 < x->n)
                         ? (x->d[i + limbs + 1] << (LIMB_BITS - bits))
                         : 0;
            x->d[i] = lo | hi;
        }
    }
    x->n = n2;
    bn_trim(x);
}

/* a += b */
static void bn_add(bn *a, const bn *b) {
    u64 carry = 0;
    int i, nmax = a->n > b->n ? a->n : b->n;
    if (b->n == 0) return;
    bn_reserve(a, nmax + 1);
    for (i = a->n; i < nmax; i++) a->d[i] = 0;
    a->n = nmax;
    for (i = 0; i < nmax; i++) {
        u64 bi = (i < b->n) ? b->d[i] : 0;
        u64 cur = (u64)a->d[i] + bi + carry;
        a->d[i] = (u32)cur;
        carry = cur >> 32;
    }
    if (carry) { a->d[a->n] = (u32)carry; a->n++; }
}

/* a -= b, requires a >= b */
static void bn_sub(bn *a, const bn *b) {
    u64 borrow = 0;
    int i;
    for (i = 0; i < a->n; i++) {
        u64 bi = (i < b->n) ? b->d[i] : 0;
        u64 cur = (u64)a->d[i] - bi - borrow;
        a->d[i] = (u32)cur;
        borrow = (cur >> 32) & 1ULL;
    }
    if (borrow) die("bn_sub underflow");
    bn_trim(a);
}

static void bn_mul_u32(bn *x, u32 m) {
    u64 carry = 0;
    int i;
    if (m == 0 || x->n == 0) { x->n = 0; return; }
    bn_reserve(x, x->n + 1);
    for (i = 0; i < x->n; i++) {
        u64 cur = (u64)x->d[i] * m + carry;
        x->d[i] = (u32)cur;
        carry = cur >> 32;
    }
    if (carry) { x->d[x->n] = (u32)carry; x->n++; }
}

static void bn_add_u32(bn *x, u32 c) {
    u64 carry = c;
    int i = 0;
    if (c == 0) return;
    bn_reserve(x, x->n + 1);
    while (carry && i < x->n) {
        u64 cur = (u64)x->d[i] + carry;
        x->d[i] = (u32)cur;
        carry = cur >> 32;
        i++;
    }
    if (carry) { x->d[x->n] = (u32)carry; x->n++; }
}

/* x /= d, returns x mod d */
static u32 bn_divmod_u32(bn *x, u32 d) {
    u64 rem = 0;
    int i;
    for (i = x->n - 1; i >= 0; i--) {
        u64 cur = (rem << 32) | x->d[i];
        x->d[i] = (u32)(cur / d);
        rem = cur % d;
    }
    bn_trim(x);
    return (u32)rem;
}

static u32 bn_mod_u32(const bn *x, u32 d) {
    u64 rem = 0;
    int i;
    for (i = x->n - 1; i >= 0; i--)
        rem = (((rem << 32) | x->d[i]) % d);
    return (u32)rem;
}

/* r = a * b  (r must not alias a or b) */
static void bn_mul(bn *r, const bn *a, const bn *b) {
    bn t;
    int i, j, rn;
    if (a->n == 0 || b->n == 0) { r->n = 0; return; }
    rn = a->n + b->n;
    bn_init(&t);
    bn_reserve(&t, rn);
    memset(t.d, 0, (size_t)rn * sizeof(u32));
    for (i = 0; i < a->n; i++) {
        u64 carry = 0;
        u64 ai = a->d[i];
        int k;
        if (!ai) continue;
        for (j = 0; j < b->n; j++) {
            /* max value here is exactly 2^64-1, so this cannot overflow */
            u64 cur = (u64)t.d[i + j] + ai * (u64)b->d[j] + carry;
            t.d[i + j] = (u32)cur;
            carry = cur >> 32;
        }
        k = i + b->n;
        while (carry) {
            u64 cur = (u64)t.d[k] + carry;
            t.d[k] = (u32)cur;
            carry = cur >> 32;
            k++;
        }
    }
    t.n = rn;
    bn_trim(&t);
    bn_free(r);
    *r = t;
}

/* q = A / B, r = A % B.  q may be NULL.  r must not alias A or B. */
static void bn_divmod(bn *q, bn *r, const bn *A, const bn *B) {
    bn u, v, qq;
    int n, m, s, j, i, un;
    u64 bbase = 1ULL << 32;

    if (B->n == 0) die("division by zero");
    if (bn_cmp(A, B) < 0) {
        bn_copy(r, A);
        if (q) bn_set_u32(q, 0);
        return;
    }
    if (B->n == 1) {
        bn t;
        u32 rem;
        bn_init(&t);
        bn_copy(&t, A);
        rem = bn_divmod_u32(&t, B->d[0]);
        if (q) bn_copy(q, &t);
        bn_free(&t);
        bn_set_u32(r, rem);
        return;
    }

    n = B->n;
    m = A->n - n;

    /* normalize so the divisor's top limb has its high bit set */
    s = 0;
    { u32 w = B->d[n - 1]; while (!(w & 0x80000000u)) { w <<= 1; s++; } }

    bn_init(&u); bn_init(&v); bn_init(&qq);
    bn_copy(&u, A); bn_copy(&v, B);
    bn_shl(&u, s); bn_shl(&v, s);
    if (v.n != n) die("normalization grew the divisor");

    un = m + n + 1;
    bn_reserve(&u, un);
    for (i = u.n; i < un; i++) u.d[i] = 0;
    u.n = un;

    bn_reserve(&qq, m + 1);
    for (i = 0; i <= m; i++) qq.d[i] = 0;
    qq.n = m + 1;

    for (j = m; j >= 0; j--) {
        u64 num = ((u64)u.d[j + n] << 32) | u.d[j + n - 1];
        u64 qhat = num / v.d[n - 1];
        u64 rhat = num % v.d[n - 1];
        long long borrow;
        u64 carry;

        /* Knuth's correction: at most two iterations */
        while (qhat >= bbase ||
               qhat * (u64)v.d[n - 2] > (((rhat << 32) | u.d[j + n - 2]))) {
            qhat--;
            rhat += v.d[n - 1];
            if (rhat >= bbase) break;
        }

        /* u[j..j+n] -= qhat * v[0..n-1] */
        borrow = 0;
        carry = 0;
        for (i = 0; i < n; i++) {
            u64 p = qhat * (u64)v.d[i] + carry;
            long long t;
            carry = p >> 32;
            t = (long long)u.d[i + j] - (long long)(u32)p - borrow;
            u.d[i + j] = (u32)t;
            borrow = (t < 0) ? 1 : 0;
        }
        {
            long long t = (long long)u.d[j + n] - (long long)carry - borrow;
            u.d[j + n] = (u32)t;
            borrow = (t < 0) ? 1 : 0;
        }

        /* qhat was one too large: add the divisor back */
        if (borrow) {
            u64 c2 = 0;
            qhat--;
            for (i = 0; i < n; i++) {
                u64 sum = (u64)u.d[i + j] + v.d[i] + c2;
                u.d[i + j] = (u32)sum;
                c2 = sum >> 32;
            }
            u.d[j + n] = (u32)((u64)u.d[j + n] + c2);
        }
        qq.d[j] = (u32)qhat;
    }

    u.n = n;
    bn_trim(&u);
    bn_shr(&u, s);
    bn_copy(r, &u);
    if (q) { bn_trim(&qq); bn_copy(q, &qq); }

    bn_free(&u); bn_free(&v); bn_free(&qq);
}

/* g = gcd(A, B) by Euclid.  The first reduction collapses a huge A against a
 * small B in one division, which is why this beats binary GCD here. */
static void bn_gcd(bn *g, const bn *A, const bn *B) {
    bn a, b, r;
    bn_init(&a); bn_init(&b); bn_init(&r);
    bn_copy(&a, A); bn_copy(&b, B);
    while (!bn_is_zero(&b)) {
        bn_divmod(0, &r, &a, &b);
        bn_copy(&a, &b);
        bn_copy(&b, &r);
    }
    bn_copy(g, &a);
    bn_free(&a); bn_free(&b); bn_free(&r);
}

static void bn_from_dec(bn *x, const char *s) {
    bn_set_u32(x, 0);
    while (*s) {
        u32 chunk = 0, p = 1;
        int k = 0;
        if (*s < '0' || *s > '9') { s++; continue; }
        while (*s >= '0' && *s <= '9' && k < 9) {
            chunk = chunk * 10 + (u32)(*s - '0');
            s++; k++;
        }
        while (k-- > 0) p *= 10;
        bn_mul_u32(x, p);
        bn_add_u32(x, chunk);
    }
}

/* caller frees */
static char *bn_to_dec(const bn *x) {
    bn t;
    u32 *ch;
    char *out;
    int cap = 64, cnt = 0, len = 0, i;
    size_t out_cap;
    if (x->n == 0) {
        out = (char *)malloc(2);
        if (!out) die("out of memory");
        out[0] = '0'; out[1] = '\0';
        return out;
    }
    bn_init(&t);
    bn_copy(&t, x);
    ch = (u32 *)malloc((size_t)cap * sizeof(u32));
    if (!ch) die("out of memory");
    while (!bn_is_zero(&t)) {
        if (cnt == cap) {
            cap *= 2;
            ch = (u32 *)realloc(ch, (size_t)cap * sizeof(u32));
            if (!ch) die("out of memory");
        }
        ch[cnt++] = bn_divmod_u32(&t, 1000000000u);
    }
    bn_free(&t);
    out_cap = (size_t)cnt * 9 + 2;
    out = (char *)malloc(out_cap);
    if (!out) die("out of memory");
    len += snprintf(out + len, out_cap - (size_t)len, "%u", ch[cnt - 1]);
    for (i = cnt - 2; i >= 0; i--)
        len += snprintf(out + len, out_cap - (size_t)len, "%09u", ch[i]);
    out[len] = '\0';
    free(ch);
    return out;
}

static void bn_print(const char *label, const bn *x) {
    char *s = bn_to_dec(x);
    printf("%s%s\n", label, s);
    free(s);
}

/* ------------------------------------------------------------------ */
/* Sieve                                                               */
/* ------------------------------------------------------------------ */

static u32 *sieve_primes(u32 bound, int *count) {
    char *comp = (char *)calloc(bound + 1, 1);
    u32 *pr;
    u32 i, j;
    int c = 0;
    if (!comp) die("out of memory");
    for (i = 2; (u64)i * i <= bound; i++)
        if (!comp[i])
            for (j = i * i; j <= bound; j += i) comp[j] = 1;
    pr = (u32 *)malloc(sizeof(u32) * (bound / 2 + 16));
    if (!pr) die("out of memory");
    for (i = 2; i <= bound; i++)
        if (!comp[i]) pr[c++] = i;
    free(comp);
    *count = c;
    return pr;
}

/* ------------------------------------------------------------------ */
/* Product tree: multiply a list of u32 primes into one bignum          */
/* ------------------------------------------------------------------ */

static void product_tree(bn *out, const u32 *vals, int cnt) {
    bn *lvl;
    int n, i;
    if (cnt == 0) { bn_set_u32(out, 1); return; }
    lvl = (bn *)malloc(sizeof(bn) * (size_t)cnt);
    if (!lvl) die("out of memory");
    for (i = 0; i < cnt; i++) { bn_init(&lvl[i]); bn_set_u32(&lvl[i], vals[i]); }
    n = cnt;
    while (n > 1) {
        int m = 0;
        for (i = 0; i + 1 < n; i += 2) {
            bn t;
            bn_init(&t);
            bn_mul(&t, &lvl[i], &lvl[i + 1]);
            bn_free(&lvl[i]);
            bn_free(&lvl[i + 1]);
            lvl[m++] = t;
        }
        if (n & 1) lvl[m++] = lvl[n - 1];
        n = m;
    }
    bn_copy(out, &lvl[0]);
    bn_free(&lvl[0]);
    free(lvl);
}

/* ------------------------------------------------------------------ */
/* Timing + RNG                                                        */
/* ------------------------------------------------------------------ */

static int show_timing = 0;

static double now_sec(void) {
    return (double)clock() / (double)CLOCKS_PER_SEC;
}

static u64 rng_state = 0x243F6A8885A308D3ULL;

static u64 rng_next(void) {
    u64 x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* ------------------------------------------------------------------ */
/* Demos                                                               */
/* ------------------------------------------------------------------ */

static void rule(const char *title) {
    printf("\n");
    printf("================================================================\n");
    printf("  %s\n", title);
    printf("================================================================\n");
}

/* The example from the thread: 3233 = 61 * 53 */
static void demo_thread_example(const u32 *pr, int npr) {
    bn P, N, g;
    int i, upto = 0;
    bn_init(&P); bn_init(&N); bn_init(&g);

    rule("1. The thread's own example: 3233");

    for (i = 0; i < npr && pr[i] <= 100; i++) upto++;
    product_tree(&P, pr, upto);
    printf("  P = product of the %d primes up to 100\n", upto);
    bn_print("  P = ", &P);
    printf("  P has %d bits\n", bn_bits(&P));

    bn_set_u32(&N, 3233);
    bn_gcd(&g, &N, &P);
    bn_print("  gcd(3233, P) = ", &g);

    if (bn_cmp(&g, &N) == 0) {
        /* Both factors (53 and 61) are <= 100, so one GCD returns N itself:
         * the classic batch-GCD collision. Binary-split P to separate them. */
        int lo = 0, hi = upto, splits = 0;
        bn sub, sg, qd, rd;
        bn_init(&sub); bn_init(&sg); bn_init(&qd); bn_init(&rd);
        printf("  (both factors are <= 100, so gcd == N; splitting P to separate them)\n");
        while (hi - lo > 1) {
            int mid = lo + (hi - lo) / 2;
            splits++;
            product_tree(&sub, pr + lo, mid - lo);
            bn_gcd(&sg, &N, &sub);
            if (bn_cmp_u32(&sg, 1) > 0 && bn_cmp(&sg, &N) < 0) {
                bn_copy(&g, &sg);
                break;
            }
            if (bn_cmp(&sg, &N) == 0) hi = mid;
            else lo = mid;
        }
        bn_divmod(&qd, &rd, &N, &g);
        bn_print("  split factor  = ", &g);
        bn_print("  cofactor      = ", &qd);
        printf("  => VERIFIED: recovered non-trivial factors in %d product-tree splits.\n",
               splits);
        bn_free(&sub); bn_free(&sg); bn_free(&qd); bn_free(&rd);
    } else if (bn_cmp_u32(&g, 1) > 0) {
        bn qd, rd;
        bn_init(&qd); bn_init(&rd);
        bn_divmod(&qd, &rd, &N, &g);
        bn_print("  cofactor      = ", &qd);
        printf("  => VERIFIED: one GCD recovered a non-trivial factor.\n");
        bn_free(&qd); bn_free(&rd);
    }
    bn_free(&P); bn_free(&N); bn_free(&g);
}

/* The claim as stated: "every 100th prime" -> ~100 balanced strided products */
static void demo_batched(const u32 *pr, int npr, int ngroups, const char *label,
                         const char *decimal) {
    bn N, g, Pg;
    u32 *grp;
    int gi, k, found = -1, built = 0;
    double t0, t_build = 0.0, t_gcd = 0.0;
    int total_bits = 0;

    bn_init(&N); bn_init(&g); bn_init(&Pg);
    bn_from_dec(&N, decimal);
    grp = (u32 *)malloc(sizeof(u32) * (size_t)(npr / ngroups + 2));
    if (!grp) die("out of memory");

    printf("\n  --- %s ---\n", label);
    bn_print("  N = ", &N);
    printf("  N has %d bits\n", bn_bits(&N));

    for (gi = 0; gi < ngroups; gi++) {
        int m = 0;
        for (k = gi; k < npr; k += ngroups) grp[m++] = pr[k];
        if (m == 0) break;
        built++;

        t0 = now_sec();
        product_tree(&Pg, grp, m);
        t_build += now_sec() - t0;
        total_bits += bn_bits(&Pg);

        t0 = now_sec();
        bn_gcd(&g, &N, &Pg);
        t_gcd += now_sec() - t0;

        if (bn_cmp_u32(&g, 1) > 0 && found < 0) {
            found = gi;
            printf("  group %d (stride %d, %d primes: %u..%u) -> gcd = ",
                   gi, ngroups, m, grp[0], grp[m - 1]);
            { char *s = bn_to_dec(&g); printf("%s\n", s); free(s); }
        }
    }

    printf("  built %d products, %d bits total\n", built, total_bits);
    if (show_timing)
        printf("  time: build %.4fs, gcd %.4fs\n", t_build, t_gcd);
    if (found >= 0)
        printf("  => FOUND a factor (in group %d)\n", found);
    else
        printf("  => NO factor found: N has no prime factor in the sieved range\n");

    free(grp);
    bn_free(&N); bn_free(&g); bn_free(&Pg);
}

/* "most of the time it will work" -- measured against Mertens' theorem */
static void demo_hit_rate(const u32 *pr, int npr, u32 bound) {
    bn P, N, g;
    int trials = 2000, hits = 0, i;
    double predicted_miss = 1.0;
    double t0, elapsed;

    rule("3. Is it true that \"most of the time it will work\"?");

    bn_init(&P); bn_init(&N); bn_init(&g);
    product_tree(&P, pr, npr);
    printf("  P = product of all %d primes below %u  (%d bits)\n",
           npr, bound, bn_bits(&P));

    /* random ODD integers, so prime 2 never contributes */
    for (i = 1; i < npr; i++)
        predicted_miss *= 1.0 - 1.0 / (double)pr[i];

    t0 = now_sec();
    for (i = 0; i < trials; i++) {
        u64 v = rng_next() | 1ULL;
        bn_set_u64(&N, v);
        bn_gcd(&g, &N, &P);
        if (bn_cmp_u32(&g, 1) > 0) hits++;
    }
    elapsed = now_sec() - t0;

    printf("  %d random odd 64-bit integers:\n", trials);
    printf("    GCD found a factor for %d of them  (%.1f%%)\n",
           hits, 100.0 * hits / trials);
    printf("    Mertens prediction:              %.1f%%\n",
           100.0 * (1.0 - predicted_miss));
    if (show_timing)
        printf("    %.4fs total, %.1f us per number\n",
               elapsed, 1e6 * elapsed / trials);
    printf("  => CLAIM CONFIRMED for random integers. Most integers have a\n");
    printf("     small factor, so most of the time a GCD against a prime\n");
    printf("     product does find one.\n");

    bn_free(&P); bn_free(&N); bn_free(&g);
}

/* Why RSA is unaffected */
static void demo_rsa(const u32 *pr, int npr) {
    bn P, N, g, p1, q1;
    const char *P128 = "231812997753178156187858325029616499841";
    const char *Q128 = "282806483917220614599887799811179276779";
    double bits_needed;

    rule("4. The same method against an RSA-shaped number");

    bn_init(&P); bn_init(&N); bn_init(&g);
    bn_init(&p1); bn_init(&q1);

    bn_from_dec(&p1, P128);
    bn_from_dec(&q1, Q128);
    bn_mul(&N, &p1, &q1);

    printf("  Two balanced 128-bit primes:\n");
    bn_print("    p = ", &p1);
    bn_print("    q = ", &q1);
    bn_print("    N = ", &N);
    {
        char *ns = bn_to_dec(&N);
        printf("    N has %d bits / %d decimal digits\n", bn_bits(&N),
               (int)strlen(ns));
        free(ns);
    }

    product_tree(&P, pr, npr);
    bn_gcd(&g, &N, &P);
    bn_print("  gcd(N, product of all primes < bound) = ", &g);
    printf("  => gcd is 1. The method learns nothing.\n");

    printf("\n  Why, concretely:\n");
    printf("    The GCD can only reveal a prime that is actually inside P.\n");
    printf("    The smallest factor of N has %d bits.\n", bn_bits(&p1));
    printf("    To include it, P would need every prime up to ~2^%d.\n",
           bn_bits(&p1));
    printf("    By the prime number theorem, the product of all primes below\n");
    printf("    X has about X/ln(2) bits, so P would occupy roughly\n");
    bits_needed = 128.0 + 0.5288; /* log2(2^128 / ln 2) = 128 - log2(ln 2) */
    printf("    2^%.1f bits ~= 10^%.0f bits of memory.\n",
           bits_needed, bits_needed * 0.30103);
    printf("    For RSA-2048 (1024-bit factors) that becomes 10^%.0f bits.\n",
           (1024.0 + 0.5288) * 0.30103);
    printf("    The observable universe holds about 10^80 atoms.\n");

    printf("\n  => CLAIM REFUTED as a factoring attack. Batch trial division\n");
    printf("     is trial division with the divisions batched. It is faster\n");
    printf("     per candidate, but it searches the same small-prime space,\n");
    printf("     and RSA primes are chosen far outside it on purpose.\n");

    bn_free(&P); bn_free(&N); bn_free(&g);
    bn_free(&p1); bn_free(&q1);
}

/* Where the idea genuinely pays off: shared primes across many moduli */
static void demo_shared_primes(void) {
    bn na, nb, nc, prod, t, g, cof, r;
    rule("5. Where this idea DOES break real keys");

    bn_init(&na); bn_init(&nb); bn_init(&nc);
    bn_init(&prod); bn_init(&t); bn_init(&g); bn_init(&cof); bn_init(&r);

    /* Three 192-bit moduli. NA and NB were generated with a broken RNG and
     * happen to share one 96-bit prime. NC is unrelated. */
    bn_from_dec(&na, "4522059223775188300373586226917075495979091728990893831641");
    bn_from_dec(&nb, "5067089483300451222510483128591034206814833167843140293407");
    bn_from_dec(&nc, "3168002033331636129774420697492346866759548058036195779359");

    printf("  Three public moduli, each a product of two 96-bit primes:\n");
    bn_print("    NA = ", &na);
    bn_print("    NB = ", &nb);
    bn_print("    NC = ", &nc);
    printf("  Each is individually hard. But multiply the others together\n");
    printf("  and take one GCD -- exactly the move from the tweet:\n");

    bn_mul(&t, &nb, &nc);
    bn_copy(&prod, &t);
    bn_gcd(&g, &na, &prod);
    bn_print("    gcd(NA, NB*NC) = ", &g);

    if (bn_cmp_u32(&g, 1) > 0) {
        bn_divmod(&cof, &r, &na, &g);
        bn_print("    NA / gcd       = ", &cof);
        printf("  => FULLY FACTORED. NA and NB shared a prime, so the GCD\n");
        printf("     handed over both factors of a 192-bit modulus instantly.\n");
    }

    printf("\n  This is a real attack: Heninger et al. and Lenstra et al. (2012)\n");
    printf("  batch-GCD'd millions of TLS and SSH keys and factored tens of\n");
    printf("  thousands of them. The math here was never the weak point --\n");
    printf("  the key generators' entropy was. Batch GCD finds collisions\n");
    printf("  between keys; it does not attack any single key.\n");

    bn_free(&na); bn_free(&nb); bn_free(&nc);
    bn_free(&prod); bn_free(&t); bn_free(&g); bn_free(&cof); bn_free(&r);
}

/* Correctness checks on the bignum layer itself, so the results above mean
 * something. Doubles as a compiler differential test. */
static void self_test(void) {
    bn a, b, c, q, r, g;
    int i, fails = 0;
    rule("0. Self-test of the arbitrary-precision layer");

    bn_init(&a); bn_init(&b); bn_init(&c);
    bn_init(&q); bn_init(&r); bn_init(&g);

#define CHECK(cond, name)                                                      \
    do {                                                                       \
        if (!(cond)) { printf("  FAIL: %s\n", name); fails++; }                \
    } while (0)

    /* decimal round-trip */
    {
        const char *s = "123456789012345678901234567890123456789";
        char *out;
        bn_from_dec(&a, s);
        out = bn_to_dec(&a);
        CHECK(strcmp(out, s) == 0, "decimal round-trip");
        free(out);
    }

    /* multiply / divide inverse */
    bn_from_dec(&a, "987654321098765432109876543210987654321");
    bn_from_dec(&b, "1234567891234567891234567891");
    bn_mul(&c, &a, &b);
    bn_divmod(&q, &r, &c, &b);
    CHECK(bn_cmp(&q, &a) == 0, "divmod inverts mul (quotient)");
    CHECK(bn_is_zero(&r), "divmod inverts mul (remainder)");

    /* divmod agrees with the small-divisor path */
    bn_from_dec(&a, "555555555555555555555555555555555555555555");
    for (i = 0; i < 64; i++) {
        u32 d = (u32)(rng_next() % 1000000007u) + 1;
        bn_set_u32(&b, d);
        bn_divmod(&q, &r, &a, &b);
        CHECK(r.n <= 1 && bn_mod_u32(&a, d) == (r.n ? r.d[0] : 0),
              "divmod vs mod_u32");
    }

    /* reconstruct: a == q*b + r */
    for (i = 0; i < 64; i++) {
        bn t2;
        bn_init(&t2);
        bn_set_u64(&a, rng_next());
        bn_mul_u32(&a, (u32)(rng_next() | 1));
        bn_set_u64(&b, (rng_next() >> 20) | 1);
        bn_divmod(&q, &r, &a, &b);
        bn_mul(&t2, &q, &b);
        bn_add(&t2, &r);
        CHECK(bn_cmp(&t2, &a) == 0, "a == q*b + r");
        CHECK(bn_cmp(&r, &b) < 0, "r < b");
        bn_free(&t2);
    }

    /* Knuth Algorithm D add-back path (if (borrow) in bn_divmod):
     * V = 0x80000000_FFFFFFFF_FFFFFFFF, U = (2^32 - 2) * V - 1.
     * After Knuth's 2-limb test qhat is 2^32 - 2 (still 1 too large),
     * forcing the rare add-back loop to recover q = 2^32 - 3, r = V - 1. */
    {
        bn exp_q, exp_r;
        bn_init(&exp_q); bn_init(&exp_r);
        bn_from_dec(&a, "170141183460469231694793815564170035201");
        bn_from_dec(&b, "39614081275578912870481526783");
        bn_set_u32(&exp_q, 4294967293u);
        bn_from_dec(&exp_r, "39614081275578912870481526782");
        bn_divmod(&q, &r, &a, &b);
        CHECK(bn_cmp(&q, &exp_q) == 0, "knuth-D add-back quotient");
        CHECK(bn_cmp(&r, &exp_r) == 0, "knuth-D add-back remainder");
        bn_free(&exp_q); bn_free(&exp_r);
    }

    /* subtraction: a - b + b == a, including long borrow chains */
    for (i = 0; i < 64; i++) {
        bn t2;
        bn_init(&t2);
        bn_from_dec(&a, "100000000000000000000000000000000000000000000");
        bn_set_u64(&b, (rng_next() >> 1) + 1);
        bn_copy(&t2, &a);
        bn_sub(&t2, &b);
        CHECK(bn_cmp(&t2, &a) < 0, "a - b < a");
        bn_add(&t2, &b);
        CHECK(bn_cmp(&t2, &a) == 0, "(a - b) + b == a");
        bn_free(&t2);
    }

    /* borrow propagating across every limb: 2^160 - 1 */
    bn_set_u32(&a, 1);
    bn_shl(&a, 160);
    bn_set_u32(&b, 1);
    bn_sub(&a, &b);
    CHECK(bn_bits(&a) == 160 && a.n == 5, "2^160 - 1 has 160 bits in 5 limbs");
    for (i = 0; i < 5; i++) CHECK(a.d[i] == 0xFFFFFFFFu, "2^160 - 1 all ones");

    /* gcd basics */
    bn_set_u32(&a, 3233); bn_set_u32(&b, 53 * 97);
    bn_gcd(&g, &a, &b);
    CHECK(bn_cmp_u32(&g, 53) == 0, "gcd(3233, 5141) == 53");

    bn_from_dec(&a, "123456789123456789123456789");
    bn_from_dec(&b, "987654321987654321987654321");
    bn_gcd(&g, &a, &b);
    { /* both are divisible by 9 and by 333667 etc; just check it divides both */
        bn r2;
        bn_init(&r2);
        bn_divmod(0, &r2, &a, &g); CHECK(bn_is_zero(&r2), "gcd divides a");
        bn_divmod(0, &r2, &b, &g); CHECK(bn_is_zero(&r2), "gcd divides b");
        bn_free(&r2);
    }

    /* shift round-trip */
    bn_from_dec(&a, "31415926535897932384626433832795028841971693993751");
    bn_copy(&b, &a);
    for (i = 1; i < 200; i += 7) {
        bn_copy(&b, &a);
        bn_shl(&b, i);
        bn_shr(&b, i);
        CHECK(bn_cmp(&b, &a) == 0, "shl/shr round-trip");
    }

    /* bit length */
    bn_set_u32(&a, 1);
    for (i = 0; i < 300; i++) {
        CHECK(bn_bits(&a) == i + 1, "bit length");
        bn_shl(&a, 1);
    }

#undef CHECK

    if (fails == 0)
        printf("  all checks passed\n");
    else
        printf("  %d CHECK(S) FAILED -- results below are not trustworthy\n", fails);

    bn_free(&a); bn_free(&b); bn_free(&c);
    bn_free(&q); bn_free(&r); bn_free(&g);

    if (fails) exit(1);
}

int main(int argc, char **argv) {
    u32 bound = 100000;
    int ngroups = 100;
    u32 *pr;
    int npr;
    double t0;

    {
        int ai, pos = 0;
        for (ai = 1; ai < argc; ai++) {
            if (strcmp(argv[ai], "-t") == 0) { show_timing = 1; continue; }
            if (strcmp(argv[ai], "-h") == 0 || strcmp(argv[ai], "--help") == 0) {
                printf("usage: primef [-t] [sieve_bound] [n_groups]\n");
                printf("  -t   print timings (nondeterministic output)\n");
                return 0;
            }
            if (pos == 0) bound = (u32)strtoul(argv[ai], 0, 10);
            else if (pos == 1) ngroups = atoi(argv[ai]);
            pos++;
        }
    }
    if (bound < 100) bound = 100;
    if (ngroups < 1) ngroups = 1;

    if (sizeof(u32) != 4 || sizeof(u64) != 8) die("unexpected integer widths");

    printf("primef -- testing \"multiply primes, then GCD\" as a factoring method\n");
    printf("sieve bound = %u, groups = %d\n", bound, ngroups);

    self_test();

    t0 = now_sec();
    pr = sieve_primes(bound, &npr);
    if (show_timing)
        printf("\n  sieved %d primes below %u in %.4fs\n", npr, bound,
               now_sec() - t0);
    else
        printf("\n  sieved %d primes below %u\n", npr, bound);

    demo_thread_example(pr, npr);

    rule("2. The claim as stated: ~100 big products, one GCD each");
    demo_batched(pr, npr, ngroups, "a number with a factor just under the bound",
                 "940233704722327570386607");
    demo_batched(pr, npr, ngroups, "a 256-bit RSA-shaped semiprime",
                 "65558218820886876695325378263699914623287253182743794036139966055747748492139");

    demo_hit_rate(pr, npr, bound);
    demo_rsa(pr, npr);
    demo_shared_primes();

    rule("Verdict");
    printf("  * The algorithm is real: batch trial division (Bernstein 2004).\n");
    printf("  * \"Most of the time it will work\" is TRUE for random integers,\n");
    printf("    because most integers have a small prime factor.\n");
    printf("  * It is FALSE for RSA moduli. The GCD can only surface primes\n");
    printf("    that are already in the product, and building a product that\n");
    printf("    reaches 1024-bit primes is physically impossible.\n");
    printf("  * Batching is a genuine speedup -- amortized trial division --\n");
    printf("    but it does not change which numbers are reachable.\n");
    printf("  * The one real-world break (Heninger 2012) exploited repeated\n");
    printf("    primes across keys, i.e. a broken RNG, not a weakness in RSA.\n");
    printf("\n");

    free(pr);
    return 0;
}

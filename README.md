# primef

Validating a claim from [this X thread](https://x.com/kellogsfan_68/status/2136439898802639323):

> multiply every 100th prime together up to some number so you have 100 really
> big numbers and then pass it to the greatest common divisor algorithm. most of
> the time it will work, not sure how fast it is though

— replying to a post about RSA factoring.

## Verdict

**The algorithm is real.** It's *batch trial division*, published by D.J. Bernstein
in "How to find smooth parts of integers" (2004), and the product-tree
formulation is standard. Nothing here is a novel attack.

**"Most of the time it will work" is true — for random integers.** Measured on
2000 random odd 64-bit integers against the product of all 9592 primes below
10^5: a factor was found **90.5%** of the time (1811/2000). Mertens' third theorem predicts
90.2%. The agreement is the point: most integers have a small prime factor, so
of course a GCD against a prime product usually finds one.

**It is false for RSA.** A GCD can only surface a prime that is *already inside
the product*. RSA primes are chosen to be large specifically so they are not.
To reach 128-bit factors the product would need ~10^39 bits of storage; for
RSA-2048's 1024-bit factors, ~10^308 bits. The observable universe has ~10^80
atoms. Batching makes trial division faster per candidate — it does not change
which numbers it can reach.

**Where the idea does work.** Batch GCD *across many moduli* is a real, deployed
attack: Heninger et al. and Lenstra et al. (2012) batch-GCD'd millions of TLS
and SSH public keys and factored tens of thousands of them. Demo 5 reproduces
this on 192-bit moduli — two keys sharing a prime are both fully factored by one
GCD. That exploited broken key-generation entropy, not a weakness in RSA.

## Build and run

```sh
cc -O2 -o primef primef.c
./primef                 # deterministic output
./primef -t              # add timings
./primef 2000000 100     # sieve bound, number of groups
```

Self-contained: arbitrary-precision integers (base-2^32 limbs), schoolbook
multiply, Knuth algorithm D division, Euclidean GCD, product trees, a sieve.
Only stdio/stdlib/string/time; no `__int128`, no inline asm, no dependencies.

## Validation performed

- **Self-test** (demo 0) checks the bignum layer: decimal round-trip, mul/divmod
  inverse, `a == q*b + r` with `r < b`, the rare Knuth Algorithm D add-back
  branch (`if (borrow)`), borrow chains across every limb
  (`2^160 - 1`), shift round-trips, bit lengths. Exits non-zero on any failure,
  so the results below it mean something.
- **Independent cross-check.** Every published value was reproduced with
  Python's arbitrary-precision integers: the 121-bit product of primes ≤ 100,
  `gcd(3233, P) = 3233` (split via product-tree descent to `53 * 61`),
  `gcd(940233704722327570386607, P) = 99013`,
  `gcd(N_256, P) = 1`, the 143816-bit full product, and
  `gcd(NA, NB*NC) = 75284497634965880895199029427` with an exact cofactor.
- **Sanitizers.** Clean under `-fsanitize=address,undefined`.
- **Determinism.** Byte-identical output under `-O0 -O1 -O2 -O3 -Os` and on both
  arm64 and x86_64. Fixed RNG seed (xorshift64), no clock-dependent output
  unless `-t` is passed.

## Use as a compiler test

Installed as `tests/difftest/cases/bignum_batch_gcd.c` in
ccc (Claude's C Compiler), a separate repository. It is a good fit for that harness:
deterministic stdout, self-checking, and it leans hard on 64-bit multiply and
divide, long carry/borrow chains, shift-by-variable near word boundaries, and
`unsigned`/`long long` conversion rules — all places codegen bugs hide.

Status on arm64-apple-darwin: **passes**, output byte-identical to clang.

```sh
cd ~/dev/ccc && python3 tests/difftest/difftest.py --suite cases -k bignum_batch_gcd -v
```

The other targets (`ccc-x86`, `ccc-riscv`, `ccc-i686`) only fail here for lack of
Linux sysroot headers on macOS, not for anything in this program.

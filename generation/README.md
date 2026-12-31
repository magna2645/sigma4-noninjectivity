# Reconstructing the prime sets from a search

For the main result, [verification](../README_en.md) starts directly from [the distributed data](../data/README.md). These additional searches are optional. Both are much larger computations than checking a given table. Run commands from the repository root on little-endian x86-64 Linux with GNU g++, GMP, Bash and Python 3.11 or later. Keep default Python assertions enabled.

## Controls

```sh
bash generation/run.sh control
```

This builds the tools, tests factor extraction and row merging against a small trial-division example, then runs [the control family](families/control.json). The controls cover valid and intentionally invalid inputs.

## Main family

```sh
bash generation/run.sh forest
```

[The recipe](first.py) enumerates candidate primes in residue classes, combines the batches, removes rows, selects full supports for the forest and checks the expected byte digests. The command finishes by applying the main C++ verifier to the files in `work/regenerated/final/`. Search completeness is immaterial once those files pass the tests.

## Divisor-count family

```sh
bash generation/run.sh direct
```

[The specification](families/divisor.json) fixes the ranges, filters, expected counts and digests. [The driver](family.py) implements this recipe. The earlier search examined 12,019,980,019,987 sites across 66 batches, yielding 8,611,369 candidates before trimming. Allow for a long computation. This is a separate search. Its final `bases.p64` (64,484,584 bytes) and `exponents.e32` (11,076,092 bytes) are **not** the files in `data/`. The driver checks the expected digests and runs the integer product test.

With those two files already available, build the checkers with `bash generation/run.sh build`, set `d` to their directory, and use

```sh
d=work/direct/final
work/generator/trial 200000000 "$d/bases.p64" "$d/exponents.e32"
# Optional second product calculation, requiring python-flint (tested with 0.9.0)
python3 -B -Werror generation/check_product.py 200000000 "$d/bases.p64" "$d/exponents.e32"
```

The integer tests, mathematical justification and [previous results](../records/README.md) are explained in [the divisor-count proof](../proof/divisors.md). For either generation command, use a clean output directory. Preserve any interrupted run before starting again.

## Primality in the C++ checkers

[Lucas's criterion](lucas.hpp) uses a sieve for small integers. For larger $p$, factor $p-1$ completely. For every distinct prime $\ell$ dividing $p-1$, find a witness $a$ with $a^{p-1}=1\bmod p$ and $a^{(p-1)/\ell}\ne 1\bmod p$. The order of that unit is divisible by the full power of $\ell$ dividing $p-1$. Thus $p-1$ divides the order of the unit group modulo $p$, forcing $p$ to be prime. Different prime divisors may have different witnesses.

## 日本語

主証明は `bash verify.sh full` だけで検算できる。本節の探索は、素数の選び方まで再現する場合の手順である。`control` は小規模テスト、`forest` は主証明の再探索、`direct` は約数個数による別証明の再探索と検算を行う。後二者は長時間を要する。配布版作成時には小規模テストを実行し、主証明は同梱データから検算した。

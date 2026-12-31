#!/usr/bin/env python3
"""Check the table counts and integer bounds used in the two consequences notes.

Only Python's standard library is needed. Run bash verify.sh full separately
to certify primality, the row products and the main multiplicity estimate.
"""

from hashlib import sha256
import lzma
from math import factorial
from pathlib import Path
from struct import iter_unpack


DATA = Path(__file__).resolve().parents[1] / "data"
B = 200_000_000
POWER = 93_098


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_words(name, fmt):
    expected = {}
    for line in (DATA / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, filename = line.split()
        expected[filename] = digest
    with lzma.open(DATA / (name + ".xz"), "rb") as stream:
        raw = stream.read()
    require(sha256(raw).hexdigest() == expected[name], "Digest mismatch for " + name)
    for (word,) in iter_unpack(fmt, raw):
        yield word


def main():
    r = small = previous = 0
    for p in read_words("bases.p64", "<Q"):
        require(p > previous and p % 2 == 1, "Expected increasing odd bases")
        if not r:
            require(p == 11, "Unexpected first base")
        r += 1
        small += p <= B
        previous = p
    require((r, small, previous) == (3_515_085, 44_935, 39_999_865_705_853),
            "Unexpected base counts or maximum")

    entries = used = occurrences = 0
    for exponent in read_words("exponents.e32", "<I"):
        entries += 1
        used += exponent > 0
        occurrences += exponent
    require((entries, used, occurrences) == (2_769_023, 1_754_379, 32_382_669),
            "Unexpected odd label counts")
    m = used + 1  # Include the extra factor 2 in every row.
    print(f"{r:,} bases, {small:,} at most {B:,}, {m:,} labels including 2")

    # Lower bound K > 2^POWER from the main proof. All comparisons are exact.
    require(23_833_107 > 256 * POWER, "Recorded margin")
    require(2**POWER > 2**84 * 10**28_000, "Decimal digit classes")
    require(2**POWER > 10**28_025, "Relative gap")
    require(3**POWER - 1 > 2 * 2**147_555, "Unordered coprime pairs")
    require(factorial(93_099) > 10**400_000, "Prescribed gcd")
    require(factorial(8000) > 10**25_000, "Number of prime factors")
    require(10**25_000 < 2**83_334, "Modulus")
    require(POWER - 8000 - 83_334 == 1764, "Multiplicity in one residue class")
    require(POWER - small == 48_163, "Removing the small bases")
    require(r * (10**26 + 1) < B**4, "Product bound for large bases")
    require((r - m, r - 2*m) == (1_760_705, 6325), "Squares and cubes")
    print("All integer comparisons passed.")
    print("For the main proof, run bash verify.sh full separately.")


if __name__ == "__main__":
    main()

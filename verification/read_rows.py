#!/usr/bin/env python3
"""Check each row against the exponent table.

Optional detailed audit. The independent trial or plain verifier is still
required to check primality and a strict finite inequality. Little-endian
words, bit 31 ends a row. Repeated labels represent repeated factors.
"""

import argparse
import json
import time
from array import array
from collections import Counter

import plain

END = 1 << 31
need = plain.need


def audit(B, p, e, items):
    need(17 <= B <= 250000000 and 0 < len(p) <= 50_000_000, "bounds")
    primes = plain.alphabet(B)
    need(len(primes) == len(e) and sum(e) == len(items), "table dimensions")
    left = array("I", [0]) * (B // 8 + 1)
    for q, x in zip(primes, e, strict=True):
        left[q // 8] = x
    total = 0
    base = 1
    last = 1
    val = 1
    highest_power = 1
    max_power = 1
    clean = 0
    repeats = 0
    width = 0
    hist = Counter()
    for word in items:
        q = word & (END - 1)
        need(last <= q <= B and q % 8 == 1 and left[q // 8], "label order or count")
        left[q // 8] -= 1
        val *= q
        if last == q:
            max_power *= q
            repeats += 1
        else:
            max_power = q
        highest_power = max(max_power, highest_power)
        last = q
        width += 1
        need(width <= 50, "impossible row width")
        if word & END:
            need(total < len(p), "too many rows")
            x = p[total]
            need(base < x <= 2**50 and x % 2 and x**4 + 1 == 2 * val, "local product")
            base = x
            total += 1
            clean += highest_power <= B
            hist[width] += 1
            val = max_power = highest_power = last = 1
            width = 0
    need(width == 0 and total == len(p) and not any(left), "unfinished")
    return dict(
        rows=total,
        words=len(items),
        repeated_entries=repeats,
        rows_dividing_lcm=clean,
        widths=dict(sorted(hist.items())),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("B", type=int)
    parser.add_argument("p64")
    parser.add_argument("e32")
    parser.add_argument("rows")
    a = parser.parse_args()
    detail = audit(a.B, plain.read(a.p64, "Q"), plain.read(a.e32, "I"), plain.read(a.rows, "I"))
    print(json.dumps(dict(**detail, cpu_seconds=round(time.process_time(), 4)), indent=2))

"""Run the two small illustrations in the paper. Python standard library only."""
from itertools import product
from math import isqrt, prod


def sigma(n, k):
    total = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            total += d**k
            if d * d < n:
                total += (n // d)**k
    return total


def require(condition):
    if not condition:
        raise ArithmeticError("Unexpected value in the examples")


def main():
    for k, a, b in ((1, 21, 31), (2, 6, 7), (3, 184926, 194315)):
        require(sigma(a, k) == sigma(b, k))
        print(f"sigma_{k}({a}) = sigma_{k}({b}) = {sigma(a, k)}")

    mersenne = (3, 7, 31, 127, 8191)
    inputs, outputs = set(), set()
    for bits in product((0, 1), repeat=len(mersenne)):
        chosen = [p for p, bit in zip(mersenne, bits) if bit]
        n = prod(chosen)
        value = prod(p + 1 for p in chosen)
        require(sigma(n, 1) == value)
        inputs.add(n)
        outputs.add(value)
    require(len(inputs) == 32 and outputs <= {2**j for j in range(31)})
    print(f"sigma_1: {len(inputs)} inputs, at most 31 values, {len(outputs)} attained.")

    rows = [(3, (2, 41)), (331, (2, 17, 41, 8610913)), (19, (2, 17, 3833))]
    for p, factors in rows:
        require(p**4 + 1 == prod(factors))
    allowed = {}
    for bits in product((0, 1), repeat=len(rows)):
        factors = [q for bit, (_, row) in zip(bits, rows) if bit for q in row]
        if factors.count(17) == factors.count(41) == 1:
            n = prod(p for bit, (p, _) in zip(bits, rows) if bit)
            require(sigma(n, 4) == prod(factors))
            allowed[bits] = sigma(n, 4)
            print(f"{bits} gives n = {n} and sigma_4(n) = {allowed[bits]}")
    require(set(allowed) == {(0, 1, 0), (1, 0, 1)} and len(set(allowed.values())) == 2)
    print("These three rows illustrate the restrictions. Their outputs are distinct.")


if __name__ == "__main__":
    main()

"""Independent counterexample check. Python 3.10+ and the standard library."""
from collections import Counter
from math import isqrt
from pathlib import Path
import csv

N = 150_485


def require(ok):
    if not ok:
        raise ArithmeticError("check failed")


def totients(n):
    # Sum of phi(d) over all d dividing m is m.
    phi = list(range(n + 1))
    for d in range(1, n // 2 + 1):
        v = phi[d]
        for m in range(2*d, n + 1, d):
            phi[m] -= v
    return phi


def strict_parts(n):
    # E(x)=prod (1-x^i), Q(x)=prod (1+x^i).
    # Jacobi: E(x)/Q(x)=1+2 sum_{j>=1} (-1)^j x^(j*j).
    q = [0]*(n + 1)
    q[0] = 1
    for t in range(1, isqrt(n) + 1):
        a = t*(3*t-1)//2
        if a <= n:
            q[a] = (-1)**t
        if a + t <= n:
            q[a+t] = (-1)**t
    odd = [i*i for i in range(1, isqrt(n)+1, 2)]
    even = [i*i for i in range(2, isqrt(n)+1, 2)]
    for d in range(1, n+1):
        v = 0
        for i in odd:
            if i > d:
                break
            v += q[d-i]
        for i in even:
            if i > d:
                break
            v -= q[d-i]
        q[d] += 2*v
    return q


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def rows():
    phi = totients(N)
    counts = Counter()
    multiplicity = Counter()
    for k in range(1, N):
        m = N-k
        if phi[m] % 2:
            counts["nonintegral"] += 1
            continue
        t = phi[k] + phi[m]//2
        if not prime(t-1):
            counts["first failure at t-1"] += 1
        elif not prime(t+1):
            counts["first failure at t+1"] += 1
        else:
            counts["twin primes"] += 1
            multiplicity[t] += 1
    print("Ordered decompositions:", dict(counts), flush=True)
    print("Distinct twin centers:", len(multiplicity), "range:", min(multiplicity), max(multiplicity), flush=True)
    require(sum(counts.values()) == N-1)
    q = strict_parts(max(multiplicity))
    out = []
    for t, count in sorted(multiplicity.items()):
        value = q[t] + 1
        require(value > 3)
        remainder = pow(2, value-1, value)
        if remainder == 1:
            print("Unexpected pseudoprime or prime at", t)
        require(remainder != 1)
        out.append((t, count, value, remainder))
    print("Every final candidate fails Fermat's test to base two.")
    return out


def main():
    import sys
    data = rows()
    path = Path(__file__).with_name("Fermat.csv")
    header = ["t", "multiplicity", "strict_partitions_plus_one", "two_pow_value_minus_one_mod_value"]
    if sys.argv[1:] == ["--write"]:
        with path.open("w", encoding="ascii", newline="") as file:
            writer = csv.writer(file, lineterminator="\n")
            writer.writerow(header)
            writer.writerows(data)
    with path.open(encoding="ascii", newline="") as file:
        record = csv.reader(file)
        require(next(record) == header)
        require([tuple(map(int, row)) for row in record] == data)
    print("PASS. All Fermat certificates agree.")


if __name__ == "__main__":
    main()


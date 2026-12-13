"""Full census. Requires python-flint 0.9.0 for certified primality."""
import sys
from pathlib import Path
from flint import fmpz
from check import strict_parts, totients, require

LIMIT = 250_000


def main():
    q = strict_parts(LIMIT)
    positive = []
    negative = 0
    for t in range(4, LIMIT):
        if not fmpz(t-1).is_prime() or not fmpz(t+1).is_prime():
            continue
        w = q[t]+1
        if pow(2, w-1, w) != 1:
            negative += 1
            continue
        require(fmpz(w).is_prime())
        positive.append(t)
        print("Prime center", t, "with", len(str(w)), "digits in the partition test.", flush=True)
    print("Passing centers:", positive, "Fermat rejections:", negative)
    phi = totients(LIMIT)
    inv = [[] for _ in range(LIMIT+1)]
    for k in range(1, LIMIT):
        inv[phi[k]].append(k)
    covered = bytearray(LIMIT+1)
    for m in range(3, LIMIT):
        v = phi[m]//2
        for t in positive:
            if t <= v:
                continue
            for k in inv[t-v]:
                if k+m > LIMIT:
                    break
                covered[k+m] = 1
    failures = [n for n in range(76, LIMIT+1) if not covered[n]]
    print("Failed:", len(failures), "First ten:", failures[:10])
    path = Path(__file__).with_name("Exceptions.txt")
    table = "".join(str(n)+"\n" for n in failures)
    if sys.argv[1:] == ["--write"]:
        path.write_text(table, encoding="ascii", newline="\n")
    require(path.read_text(encoding="ascii") == table)
    require(failures[:2] == [391, 150485] and len(failures) == 562)
    print("PASS. First nonexcluded exception is 150485.")


if __name__ == "__main__":
    main()


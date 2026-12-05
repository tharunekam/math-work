"""Encode the completeness of the size-23 width-45 catalogue as a finite SAT instance."""
import argparse
from pathlib import Path

class Formula:
    def __init__(self, variables):
        self.variables = variables
        self.clauses = []

    def new(self):
        self.variables += 1
        return self.variables

    def add(self, *literals):
        if any(value is True for value in literals):
            return
        self.clauses.append([v for v in literals if v is not False])

    @staticmethod
    def neg(x):
        return not x if type(x) is bool else -x

    def at_least(self, points, k):
        # row[j] means that at least j of the processed positions were chosen.
        row = [True] + [False] * k
        for length, x in enumerate(points, 1):
            next_row = [True] + [False] * k
            for j in range(1, min(k, length)+1):
                z = self.new()
                a, b = row[j], row[j-1]
                self.add(self.neg(a), z)
                self.add(self.neg(b), -x, z)
                self.add(-z, a, b)
                self.add(-z, a, x)
                next_row[j] = z
            row = next_row
        return row[k]

    def write(self, path):
        with path.open("w") as f:
            print("p cnf", self.variables, len(self.clauses), file=f)
            for row in self.clauses:
                print(*row, 0, file=f)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("masks", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--additional-window-caps", action="store_true")
    args = p.parse_args()
    f = Formula(45)
    for d in range(1, 15):
        for a in range(45-3*d):
            f.add(*[-(1+a+j*d) for j in range(4)])
    target = f.at_least(list(range(1, 46)), 23)
    f.add(target)
    known = list(map(int, args.masks.read_text().splitlines()))
    assert len(known) == len(set(known)) == 2892
    for m in known:
        assert m.bit_count() == 23 and m < 1 << 45
        f.add(*[-(i+1) for i in range(45) if m >> i & 1])
    if args.additional_window_caps:
        for n, cap in [(12,8), (18,11), (24,14), (30,18), (32,18)]:
            for d in range(1, (45-1)//(n-1)+1):
                for a in range(0,45-(n-1)*d, max(1,n//3)):
                    f.add(-f.at_least([1+a+j*d for j in range(n)], cap+1))
    f.write(args.out)
    print(f.variables, len(f.clauses))


if __name__ == "__main__":
    main()

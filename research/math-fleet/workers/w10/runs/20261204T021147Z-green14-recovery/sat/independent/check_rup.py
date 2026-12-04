"""Validate text RUP refutations, including Z3 input markers. No solver is called."""
from collections import defaultdict
from pathlib import Path
import argparse
import json
import sys


class Database:
    def __init__(self, n):
        self.values = [0] * (n+1)
        self.trail = []
        self.next = 0
        self.clauses = []
        self.watch = defaultdict(list)
        self.ids = defaultdict(list)
        self.inconsistent = False

    def value(self, lit):
        result = self.values[abs(lit)]
        return result if lit > 0 else -result

    def assign(self, lit):
        val = self.value(lit)
        if val:
            return val > 0
        self.values[abs(lit)] = 1 if lit > 0 else -1
        self.trail.append(lit)
        return True

    def propagate(self):
        while self.next < len(self.trail):
            false = -self.trail[self.next]
            self.next += 1
            waiting = self.watch[false]
            i = 0
            while i < len(waiting):
                number = waiting[i]
                row = self.clauses[number]
                if row is None:
                    waiting[i] = waiting[-1]
                    waiting.pop()
                    continue
                if row[1] == false:
                    row[0], row[1] = row[1], row[0]
                assert row[0] == false
                if self.value(row[1]) != 1:
                    j = next((j for j in range(2,len(row)) if self.value(row[j]) >= 0), None)
                    if j is not None:
                        row[0], row[j] = row[j], row[0]
                        self.watch[row[0]].append(number)
                        waiting[i] = waiting[-1]
                        waiting.pop()
                        continue
                    if not self.assign(row[1]):
                        return False
                i += 1
        return True

    def add(self, row):
        # Permanent root units, even when their source later gets deleted, follow
        # from the original formula. Keeping them permits additional sound RUP steps.
        if self.inconsistent or any(self.value(x) == 1 for x in row):
            return
        residual = [x for x in row if self.value(x) == 0]
        if not residual:
            self.inconsistent = True
        elif len(residual) == 1:
            self.inconsistent = not (self.assign(residual[0]) and self.propagate())
        else:
            number = len(self.clauses)
            self.clauses.append(residual)
            self.ids[row].append(number)
            for lit in residual[:2]:
                self.watch[lit].append(number)

    def delete(self, row):
        numbers = self.ids.get(row)
        if numbers:
            self.clauses[numbers.pop()] = None
            if not numbers:
                del self.ids[row]

    def rup(self, row):
        if self.inconsistent:
            return True
        start = len(self.trail)
        consistent = all(self.assign(-lit) for lit in row) and self.propagate()
        for lit in self.trail[start:]:
            self.values[abs(lit)] = 0
        del self.trail[start:]
        self.next = start
        return not consistent


def clause(words, n):
    row = list(map(int, words))
    if not row or row[-1] != 0 or any(not 0 < abs(lit) <= n for lit in row[:-1]):
        raise ValueError("invalid literal or terminator")
    return tuple(sorted(set(row[:-1])))


def check(cnf, proof):
    original = set()
    count = 0
    with cnf.open() as f:
        for line in f:
            w = line.split()
            if not w or w[0] == "c":
                continue
            if w[0] == "p":
                if w[1] != "cnf" or count or len(w) != 4:
                    raise ValueError("invalid header")
                n, expected_count = map(int, w[2:])
                db = Database(n)
            else:
                row = clause(w,n)
                count += 1
                original.add(row)
                db.add(row)
    if count != expected_count:
        raise ValueError("formula clause count mismatch")
    result = dict(unsat=False, added_rup=0, exact_input_lines=0, deleted=0, line=0)
    with proof.open() as f:
        for i, line in enumerate(f, 1):
            result["line"] = i
            w = line.split()
            if not w or w[0] == "c":
                continue
            kind = w[0] if w[0] in ("i", "d") else "+"
            row = clause(w[1:] if kind != "+" else w,n)
            if kind == "d":
                db.delete(row)
                result["deleted"] += 1
            elif kind == "i" and row in original:
                result["exact_input_lines"] += 1
            else:
                if not db.rup(row):
                    return dict(result, reason="addition fails RUP")
                result["added_rup"] += 1
                if not row:
                    return dict(result, unsat=True, reason="derived empty clause by RUP")
                db.add(row)
    return dict(result, reason="no derived empty clause")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("cnf", type=Path)
    ap.add_argument("proof", type=Path)
    args = ap.parse_args()
    report = check(args.cnf,args.proof)
    print(json.dumps(report, indent=2))
    sys.exit(0 if report["unsat"] else 1)

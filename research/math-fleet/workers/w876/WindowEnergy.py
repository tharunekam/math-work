"""Check finite window energy for rows with distinct positive internal differences."""
from fractions import Fraction
from itertools import combinations
import argparse
import json


def check(rows, h):
    """Each row (start, width, marks) lies in [start,start+width)."""
    if h < 1:
        raise ValueError("The window length must be positive")
    seen = set()
    total_energy = 0
    total_marks = 0
    cauchy = Fraction(0)
    for start, width, marks in rows:
        marks = sorted(marks)
        if width < 1 or len(set(marks)) != len(marks):
            raise ValueError("Each row must be a set in a nonempty ambient interval")
        if any(x < start or x >= start + width for x in marks):
            raise ValueError("Coordinate outside its row")
        events = {}
        for x in marks:
            # The H-site windows containing x start at x-H+1 through x.
            events[x-h+1] = events.get(x-h+1, 0) + 1
            events[x+1] = events.get(x+1, 0) - 1
        active = mass = energy = 0
        previous = start-h+1
        for t, delta in sorted(events.items()):
            mass += (t-previous)*active
            energy += (t-previous)*active*active
            active += delta
            previous = t
        count = len(marks)
        assert active == 0 and mass == h*count
        assert (width+h-1)*energy >= mass*mass
        # Count all relevant distances independently of the event sweep.
        for i, a in enumerate(marks):
            for j in range(i+1, count):
                d = marks[j]-a
                if d >= h:
                    break
                if d in seen:
                    raise ValueError("Repeated positive internal difference below H")
                seen.add(d)
        total_marks += count
        total_energy += energy
        cauchy += Fraction(count*count, width+h-1)
    expanded = h*total_marks + 2*sum(h-d for d in seen)
    assert total_energy == expanded <= h*total_marks + h*(h-1)
    cap = Fraction(total_marks+h-1, h)
    assert cauchy <= Fraction(total_energy, h*h) <= cap
    return {"H": h, "marks": total_marks, "short_differences": len(seen),
            "window_energy": total_energy, "cauchy_sum": str(cauchy), "cap": str(cap)}


def subsets(points):
    return [a for n in range(len(points)+1) for a in combinations(points, n)]


def exhaustive():
    good = rejected = 0
    for a in subsets(range(-2, 1)):
        for b in subsets(range(5, 9)):
            differences = [y-x for row in (a, b) for x, y in combinations(row, 2)]
            for h in range(1, 9):
                short = [d for d in differences if d < h]
                valid = len(short) == len(set(short))
                try:
                    check([(-2, 3, a), (5, 4, b)], h)
                except ValueError as exc:
                    assert str(exc) == "Repeated positive internal difference below H" and not valid
                    rejected += 1
                else:
                    assert valid
                    good += 1
    return good, rejected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use normal Python so validation assertions are active")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", help="Optional W876 JSON with dyadic coordinate blocks")
    args = parser.parse_args()
    good, rejected = exhaustive()
    print(f"Exhaustive finite checks: {good} valid, {rejected} repeated-distance cases")
    if args.witness:
        with open(args.witness) as f:
            blocks = json.load(f)["coordinates"]
        rows = [(1 << j, 1 << j, block) for j, block in enumerate(blocks)]
        for h in (1, 7, 256, 16384):
            record = check(rows, h)
            print(f'H={h}, marks={record["marks"]}, distinct short differences='
                  f'{record["short_differences"]}, squared occupancy={record["window_energy"]}')

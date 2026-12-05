"""Export distinct admissible Fibonacci shifts of the required parity through 10^13."""
from pathlib import Path
import argparse


def shifts(parity, height):
    a, b, fib = 1, 2, []
    while a <= height:
        fib.append(a)
        a, b = b, a + b
    return sorted({
        x + y * y for x in fib for y in fib
        if x + y * y <= height and (x % 2 or y % 2) and (x + y * y) % 2 != parity
    })


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parity", type=int,choices=(0,1))
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    result = shifts(args.parity, 10**13)
    assert len(result) == [830, 840][args.parity]
    args.output.write_text("".join(str(x) + "\n" for x in result))

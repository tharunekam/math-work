"""Find exact rational points on Chebyshev family specializations using PARI/GP."""
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
import argparse
import json
import subprocess
import time

ROOT = Path(__file__).resolve().parent


def verify_point(point, roots):
    x, y = map(Fraction, point)
    if y * y != prod(x + root for root in roots):
        raise ValueError("PARI point does not satisfy the original curve")
    return [str(x), str(y)]


def rank_attempt(model, effort, previous_points, timeout):
    a, b, c = map(int, model["abc"])
    product = a * b * c
    roots = [a * b, a * c, b * c]
    points = [[0, product]]
    for text in model["marks"]:
        x = int(text)
        square = prod(1 + x * coefficient for coefficient in (a, b, c))
        y = isqrt(square)
        if y * y != square:
            raise ValueError("Invalid constructed input")
        points.append([product * x, product * y])
    points.extend(previous_points)
    for point in points:
        verify_point(point, roots)
    point_text = "[" + ",".join(
        "[" + ",".join(map(str, point)) + "]" for point in points
    ) + "]"
    coefficients = [0, sum(roots), 0,
                    roots[0] * roots[1] + roots[0] * roots[2] + roots[1] * roots[2],
                    prod(roots)]
    script = (
        "setrand(122);\n"
        f"E=ellinit({coefficients});\n"
        f"r=ellrank(E,{effort},{point_text});\n"
        'print("VERSION ",version());\n'
        'print("RANK ",r[1]," ",r[2]," ",r[3]);\n'
        'for(i=1,#r[4],print("POINT ",r[4][i][1]," ",r[4][i][2]));\n'
        "quit();\n"
    )
    started = time.monotonic()
    run = subprocess.run(
        ["gp", "-fq", "-s", "256000000"],
        input=script, text=True, capture_output=True, timeout=timeout
    )
    if run.returncode:
        raise ValueError(f"PARI exited {run.returncode}: {run.stderr[:400]}")
    lines = run.stdout.splitlines()
    headers = [line for line in lines if line.startswith("RANK ")]
    if len(headers) != 1:
        raise ValueError(f"Missing PARI rank output: {run.stderr[:400]}")
    lower, upper, defect = map(int, headers[0].split()[1:])
    if not 0 <= lower <= upper:
        raise ValueError("Invalid PARI rank interval")
    basis = [
        verify_point(line.split()[1:], roots)
        for line in lines if line.startswith("POINT ")
    ]
    return {
        "effort": effort,
        "lower": lower,
        "upper": upper,
        "cassels_defect": defect,
        "reduced": basis,
        "pari_version": next(line[8:] for line in lines if line.startswith("VERSION ")),
        "stderr": run.stderr,
        "elapsed_seconds": round(time.monotonic() - started, 3),
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--timeout", type=int, default=180)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    if arguments.first < 0 or arguments.count < 1 or arguments.timeout < 1:
        parser.error("Expected a nonnegative start and positive count and timeout")
    models = json.loads((ROOT / "chebyshev-general-b-candidates.json").read_text())["rows"]
    rows = []
    for index in range(arguments.first, min(arguments.first + arguments.count, len(models))):
        model = models[index]
        attempts = []
        best = None
        for effort in (0, 2, 5):
            try:
                attempt = rank_attempt(
                    model, effort, best["reduced"] if best else [], arguments.timeout
                )
                attempts.append(attempt)
                if best is None or (len(attempt["reduced"]), attempt["lower"], -attempt["upper"]) > (
                    len(best["reduced"]), best["lower"], -best["upper"]
                ):
                    best = attempt
                if len(attempt["reduced"]) == attempt["lower"] == attempt["upper"]:
                    break
            except (ValueError, subprocess.TimeoutExpired) as error:
                attempts.append({"effort": effort, "error": str(error)[:600]})
        row = {"index": index, **model, "attempts": attempts}
        if best:
            row.update({key: best[key] for key in ("lower", "upper", "reduced")})
        rows.append(row)
        arguments.output.write_text(json.dumps({"results": rows}, indent=2) + "\n")
        print(json.dumps({
            "index": index, "abc": model["abc"],
            "rank_interval": [best["lower"], best["upper"]] if best else None,
            "exact_points": len(best["reduced"]) if best else 0,
        }), flush=True)


if __name__ == "__main__":
    main()

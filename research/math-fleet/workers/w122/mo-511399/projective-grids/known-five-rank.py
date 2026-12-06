"""Acquire exact rational points for the two smallest five-input curves."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import argparse
import json
import subprocess

ROOT = Path(__file__).resolve().parent
SPEC = spec_from_file_location("chebyshev_rank", ROOT / "general-chebyshev-rank.py")
RANK = module_from_spec(SPEC)
SPEC.loader.exec_module(RANK)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    models = [
        {"abc": ["1", "24", "97"], "marks": ["1", "3", "5", "26", "3480"]},
        {"abc": ["1", "2", "53"], "marks": ["1", "8", "12", "25", "840"]},
    ]
    rows = []
    for index, model in enumerate(models):
        attempts = []
        best = None
        for effort in (0, 2, 5, 8):
            try:
                attempt = RANK.rank_attempt(
                    model, effort, best["reduced"] if best else [], timeout=180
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

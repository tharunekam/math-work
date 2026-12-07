"""Authenticate the 281 compact ordinary rows against the previously verified CRT prefix."""
import json
from pathlib import Path

from stripe_720_cell_assignments import baseline


def main():
    here=Path(__file__).resolve().parent
    fact=json.loads((here/"stripe-720-whole-plane.json").read_text())
    _,rows=baseline(here)
    source={r[0]:tuple(r) for r in rows}
    assert len(fact["ordinary_rows"])==281
    for r in fact["ordinary_rows"]:
        assert tuple(r)==source[r[0]]
    print("All 281 ordinary affine rows match the preserved 3,656-factor CRT prefix.")


if __name__=="__main__":
    main()

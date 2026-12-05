"""Transfer the exact period-window caps to the four natural square windows."""

import json
from pathlib import Path

from replay import trace_line


def check():
    root = Path(__file__).parent
    raw = json.loads((root/"endpoints.json").read_text())
    short = json.loads((root/"independent.json").read_text())
    rows = []
    for data, cert in zip(raw, short, strict=True):
        q = cert["q"]
        V, W = q*q-1, (q+2)**2
        delta = W - V
        assert data["q"] == q and 4*delta < V
        D = trace_line(q,data["polynomial"])
        pools = {"D": D, "E": 5*D % V}
        by_order = {}
        for order, cap in cert["retained_bound_with_repeated_labels"].items():
            margins = [int((pools[kind] < j*delta).sum()) for j,kind in enumerate(order,1)]
            repeated_lift_cap = 2*q + (4*W-1)//V
            by_order[order] = {"period_cap":cap, "removed_candidates":margins,
                               "square_cap":min(cap+sum(margins), repeated_lift_cap)}
        rows.append({"q":q,"W":W,"V":V,"square_sites":4*W,"orders":by_order,
                     "maximum_of_upper_bounds":max(row["square_cap"] for row in by_order.values())})
    return rows


if __name__ == "__main__":
    print(json.dumps(check(),indent=2))

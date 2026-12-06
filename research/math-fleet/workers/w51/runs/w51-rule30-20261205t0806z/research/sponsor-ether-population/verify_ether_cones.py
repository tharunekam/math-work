"""Test two alternating phases and their white-start one-tick images by direct Rule 30."""
import json
import runpy
import sys
from pathlib import Path

sponsor_tables = runpy.run_path(str(Path(__file__).with_name("ether_three_cells.py")))["sponsor_tables"]


def check(ether, phase, eastern_bits, max_horizon):
    comparisons = 0
    max_cost = 0
    for h in range(max_horizon + 1):
        center = ether[3][phase]
        row = int(center) << h
        for j in range(1, h + 1):
            row |= int(ether[(3 - j) % 7][phase]) << (h-j)
            row |= ((eastern_bits >> (j-1)) & 1) << (h+j)
        cost = row.bit_count() - int(center)
        rem = h % 7
        if phase == 0:
            west = h//7 + min(rem, 1)
        elif phase == 1:
            west = 3*(h//7) + min(rem, 2)
        else:
            west = 6*(h//7) + rem-int(rem >= 2)
        assert cost == west+(eastern_bits % (1 << h)).bit_count()
        max_cost = max(cost, max_cost)
        for t in range(h+1):
            assert bool((row >> h)&1) == (center ^ bool(t % 2)), (phase, eastern_bits, h, t)
            comparisons += 1
            row = (row << 1) ^ (row | (row >> 1))
    return {"initial_ether_phase": phase, "eastern_mask": eastern_bits,
            "windows_tested": max_horizon+1, "center_comparisons": comparisons,
            "max_exterior_population": max_cost}


def main():
    ether, _ = sponsor_tables(Path(sys.argv[1]).read_text())
    cases = [(0,32),(0,96),(1,112),(1,176),(3,31),(3,47)]
    result = [check(ether, phase, eastern_bits, 256) for phase, eastern_bits in cases]
    print(json.dumps({"max_horizon": 256, "cases": result,
                      "total_center_comparisons": sum(r["center_comparisons"] for r in result)}, indent=2))


if __name__ == "__main__":
    main()

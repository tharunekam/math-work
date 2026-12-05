"""Join complete parity sweeps to the previously verified interval ending at 10^11."""
import argparse
import json
from pathlib import Path


def row(file, lo, hi, parity):
    lines = file.read_text().splitlines()
    assert len(lines) == 1
    fields = dict(item.split("=",1) for item in lines[0].split())
    assert fields["parity"] == parity
    data = {k:int(v) for k,v in fields.items() if k != "parity"}
    wanted = (hi-lo+1)//2
    assert data["low"] == lo and data["high"] == hi
    assert data[parity+"_count"] == wanted
    assert data["small_shift_hits"] + data["large_shift_hits"] == wanted
    assert data["uncovered"] == 0
    return {"parity":parity, **data}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs",type=Path)
    parser.add_argument("stop_billions",type=int)
    args = parser.parse_args()
    assert args.stop_billions > 100
    by_parity = []
    for end in range(101, args.stop_billions+1):
        lo, hi = (end-1)*10**9+1, end*10**9
        for parity in ("odd","even"):
            by_parity.append(row(args.logs/f"{end}b-{parity}.log",lo,hi,parity))
    already = 10**11-4
    rows_counted = sum(r[r["parity"]+"_count"] for r in by_parity)
    assert already+rows_counted == hi-4
    print(json.dumps({"lower":5,"upper":hi,"total_inputs":hi-4,"uncovered":0,
                      "prior_receipt":"../odd-search/both-100b.json",
                      "new_lower":10**11+1,"new_count":rows_counted,
                      "source":"../odd-search/odd_segments.cpp",
                      "command":"verify-segment <low> <high> <parity>",
                      "compiler_flags":"-O3 -std=c++20","segments":by_parity},
                     indent=2))


if __name__ == "__main__":
    main()

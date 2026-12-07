"""Export the exact authenticated 7,735 ordinary phase rows for the local root replay."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

from stripe_720_cell_assignments import baseline


def load_rows(here):
    saved,rows=baseline(here)
    read=saved["read"]
    for filename in (
        "cell-4011-720-assignments.json",
        "cell-4011-720-full-1-19.json",
        "cell-4011-720-later-splits.json",
        "cell-4011-720-expanded.json",
        "cell-4011-720-deep-13.json",
        "stripe-720-cross-cell-54.json",
    ):
        data=read(filename)
        if "stages" in data:
            for stage in data["stages"]:
                rows.extend(stage["rows"])
        else:
            rows.extend(data["rows"])
    rows = [tuple(row) for row in rows]
    assert len(rows)==len({r[0] for r in rows})==7735
    digest=sha256()
    for row in sorted(rows):
        digest.update((" ".join(map(str,row))+"\n").encode("ascii"))
    assert digest.hexdigest()=="b746c05bbcc18529c4152455d11ce3123bf1bbebaa7a9462a8ccd063c56e21b8"
    return saved,rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    _,rows=load_rows(Path(__file__).resolve().parent)
    args.output.write_text(json.dumps(rows,separators=(",",":"))+"\n")
    print("Exported",len(rows),"authenticated ordinary phase rows.")


if __name__=="__main__":
    main()

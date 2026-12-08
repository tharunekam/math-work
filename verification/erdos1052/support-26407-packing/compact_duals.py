"""Derive and verify integral anchor prices for the reproduced 26407 weight rows."""
import argparse
import gzip
import json
from pathlib import Path

def compact(directory):
    rows = []
    for path in sorted(directory.glob("*.json")):
        data = json.loads(path.read_text())
        arm, mask = data["arm"],data["mask"]
        anchors, w, b = data["anchors"],data["weights"],data["potential"]
        assert len(w) == (1 << len(anchors)) == len(b)
        prices = [w[1 << i] for i in range(len(anchors))]
        # In this row submask 3 is the only weight above the singleton bound.
        if (arm, mask) == ("Y",29):
            prices[0] += w[3] - prices[0] - prices[1]
        def charge(s):
            return sum(c for i,c in enumerate(prices) if s & (1 << i))
        assert all(w[s] <= charge(s) for s in range(1,len(w)))
        assert sum(prices) == b[-1] == data["upper_units"] - w[0]
        rows.append(dict(arm=arm,mask=mask,anchors=anchors,prices=prices,
                         upper=data["upper_units"],weights=w))
    assert len(rows) == 66 and len({(r["arm"],r["mask"]) for r in rows}) == 66
    return rows

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("output",type=Path)
    args=parser.parse_args()
    data=compact(args.directory)
    args.output.write_bytes(gzip.compress((json.dumps(data,separators=(",",":"))+"\n").encode(),mtime=0))
    print(f"{len(data)} rows, {sum(len(row['weights'])-1 for row in data)} positive submask charges checked")

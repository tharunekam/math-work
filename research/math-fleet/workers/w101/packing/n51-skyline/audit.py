import sys
from pathlib import Path


def audit(mode, name):
    lines = Path(name).read_text().splitlines()
    fields = dict(x.split("=", 1) for x in lines if "=" in x)
    assert int(fields["nodes"]) > 0
    assert fields["status"] in {"witness", "exhausted", "partial"}
    if fields["status"] == "partial":
        assert all(v.isdigit() for v in fields["resume"].split(","))
    if fields["status"] != "witness":
        assert mode != "fixture"
        return
    widths = [16] if mode == "fixture" else [126, 176]
    wanted = {2, 3, 4, 5, 6, 7, 9} if mode == "fixture" else set(range(1, 52))
    marks = [tuple(map(int, line.split()[1:])) for line in lines if line.startswith("tile ")]
    assert len(marks) == len(wanted) and {k for _, k, *_ in marks} == wanted
    for board, side in enumerate(widths):
        tiles = [v for v in marks if v[0] == board]
        assert sum(w * h for _, _, _, _, w, h in tiles) == side * side
        for i, (_, k, x, y, w, h) in enumerate(tiles):
            assert sorted((w, h)) == [k, k + 1]
            assert 0 <= x <= side - w and 0 <= y <= side - h
            for _, _, u, v, a, b in tiles[:i]:
                assert x+w <= u or u+a <= x or y+h <= v or v+b <= y
    print("Verified", len(marks), "tiles in squares", widths)

if __name__ == "__main__":
    audit(*sys.argv[1:])

"""Verify every source-embedded western row and witness against the coordinate update."""
from pathlib import Path
from re import search
from check_forced_half import coordinate_tick


def data(source, name):
    return int(search(r"private def " + name + r" : Nat := (0x[0-9a-f]+)", source)[1], 16)


def check_source(phase, source):
    rows, hits = data(source, "rowData"), data(source, "hitData")
    maximum = -1
    for code in range(256):
        init = (rows >> (64*code)) & ((1 << 64) - 1)
        hit = (hits >> (7*code)) & 127
        row = [(init >> j) & 1 for j in range(64)]
        assert hit <= 80
        for t in range(hit + 1):
            on = int(t % 8 != phase)
            following = int((t + 1) % 8 != phase)
            if t < 64:
                target = (1-following) if on else ((code >> (t // 8)) & 1)
                assert row[0] == target
            assert bool(on and row[0] == following) == (t == hit)
            row = coordinate_tick(row, on)
        maximum = max(maximum, hit)
    return maximum


if __name__ == "__main__":
    candidate = Path(__file__).resolve().parents[2] / "candidate" / "seven-history"
    maxima = [check_source(i, (candidate / f"W51ForcedEight{i}.lean").read_text()) for i in range(8)]
    assert maxima == [71, 80, 71, 73, 74, 72, 73, 70]
    print(dict(rows=2048, support=64, extrema=maxima))

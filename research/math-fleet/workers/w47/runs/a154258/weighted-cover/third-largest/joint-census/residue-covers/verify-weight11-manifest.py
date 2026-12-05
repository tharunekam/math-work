"""Check that the three independently replayable W11 certificates exhaust the conductor universe."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent

def read(name):
    return json.loads((HERE / name).read_text())

def main():
    census = read("weight11-period-quotas.json")
    expected = {(p,int(m)) for m in census["cases"] for p in (0,1)}
    basis = read("weight11-basis-covers.json")["cases"]
    extended = read("weight11-extended-covers.json")["cases"]
    def negatives(rows):
        keys = {(r["parity"],r["M"]) for r in rows if r["feasible"] is False}
        assert len(keys) == len(rows)
        return keys
    old, wider = negatives(basis), negatives(extended)
    consumed = {}
    for path in sorted((HERE / "dual-certificates").glob("*.json")):
        data = json.loads(path.read_text())
        key = (data["p"], data["M"])
        start, end = data["start"], data["end"]
        assert 0 <= start < end <= 105
        assert len(data["branches"]) == end-start
        assert all(b["ok"] is True and all(
            x["capacity"] < x["total"] and x["minSurvivors"] >= 1 for x in b["leaves"])
            for b in data["branches"])
        seen = consumed.setdefault(key,set())
        portion = set(range(start,end))
        assert not seen & portion
        seen.update(portion)
    new = set(consumed)
    assert all(s == set(range(105)) for s in consumed.values())
    assert not old & wider and not old & new and not wider & new
    assert old | wider | new == expected and len(expected) == 202
    print(json.dumps(dict(maximal_conductors=len(expected)//2,compact=len(old),
        extended=len(wider),weighted=len(new),all_sectors=len(expected))))

if __name__ == "__main__":
    main()

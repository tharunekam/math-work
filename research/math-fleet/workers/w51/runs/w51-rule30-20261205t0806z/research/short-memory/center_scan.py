"""Independently scan center/east histories in western and split-coordinate Rule 30 rows."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
LENGTHS=(8,9)
LAST=456997


def west():
    row=1
    for t in range(LAST+1):
        yield (row>>t)&3
        row=(row<<2)^((row<<1)|row)


def halves():
    left=right=1
    for _ in range(LAST+1):
        assert (left&1)==(right&1)
        yield (left&1)|(right&2)
        left,right=((left>>1)^(left|((left<<1)|((right>>1)&1))),
                    ((right<<1)|((left>>1)&1))^(right|(right>>1)))


def scan(observations):
    history={n:0 for n in LENGTHS}
    first={n:[None]*(2**(n+1)) for n in LENGTHS}
    for t,read in enumerate(observations):
        center=read&1
        for n in LENGTHS:
            if t>=n:
                tag=2*history[n]+(read>>1)
                if first[n][tag] is None:
                    first[n][tag]=t
            history[n]=(history[n]>>1)|(center<<(n-1))
    return first


def main():
    observed=scan(west())
    assert observed==scan(halves())
    corners=json.loads((HERE/"physical-points.json").read_bytes())["points"]
    for n in LENGTHS:
        assert [e is not None for e in observed[n]]==[p is not None for p in corners[str(n)]]
    first={str(n):observed[n] for n in LENGTHS}
    expected=json.loads((HERE/"center-first-ages.json").read_bytes())
    assert expected["through"]==LAST
    assert first==expected["first_ages"]
    counts={}
    last={}
    for n,row in first.items():
        pairs=sorted((age,i) for i,age in enumerate(row) if age is not None)
        counts[n]=len(pairs)
        age,tag=pairs[-1]
        last[n]={"age":age,"w":tag//2,"z":tag%2,"previous":pairs[-2][0]}
    assert counts==expected["counts"] and last==expected["sharp_last"]
    print(json.dumps({"inclusive_last_age":LAST,"allowed_at_center":counts,"sharp_last":last},indent=2))


if __name__=="__main__":
    main()

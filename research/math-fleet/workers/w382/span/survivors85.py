"""Produce the forced middle sites and exact 38-point completions of three width-85 pairs."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
def progressions(m):
    for d in range(1,29):
        hits=m & m>>d & m>>(2*d) & m>>(3*d)
        while hits:
            a=(hits & -hits).bit_length()-1
            yield [a,a+d,a+2*d,a+3*d]
            hits &= hits-1

def check(pair):
    left,right=pair
    assert left.bit_count()==right.bit_count()==19 and left<1<<40 and right<1<<40
    joint=(right<<45)|left
    assert not list(progressions(joint))
    witnesses=[]
    for i in range(40,45):
        w=next(progressions(joint|(1<<i)))
        assert i in w and all(x==i or joint>>x&1 for x in w)
        witnesses.append(w)
    fillings=[k for k in range(32) if not list(progressions(joint|(k<<40)))]
    assert fillings==[0]
    return dict(left=left,right=right,occupied=joint,maximum=38,fillings=fillings,forced=witnesses)

if __name__=='__main__':
    import sys
    pairs=[tuple(map(int,line.split())) for line in Path(sys.argv[1]).read_text().splitlines()]
    assert len(set(pairs))==len(pairs)
    print(json.dumps([check(pair) for pair in pairs],indent=2))

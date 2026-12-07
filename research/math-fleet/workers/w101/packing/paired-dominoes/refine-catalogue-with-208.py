"""Close the 208-square inventory under every catalogued recursive oblong replacement."""
from pathlib import Path
from collections import defaultdict
import json
import runpy

HERE=Path(__file__).resolve().parent
base=runpy.run_path(str(HERE/"catalogue-with-208.py"))
labels=base["labels"]
squared_area=base["squared_area"]
corpus=base["corpus"]

def expand(children, terminal):
    ordered=sorted(labels(children),key=lambda k:len(terminal[k]))
    combined={0}
    for k in ordered:
        combined={a|b for a in combined for b in terminal[k] if not a&b}
        if not combined: break
    return combined

def main():
    from math import isqrt
    fixed=int(json.loads((HERE/"positive-square-208.json").read_text())["rawMask"],16)
    allowed=((1<<160)-1)^fixed
    rules,_=corpus.load_rules()
    by_parent=defaultdict(list)
    for p,m in rules:
        assert m>0 and m.bit_length()<p and squared_area(m)==p*(p+1)
        by_parent[p].append(m)
    assert len(rules)==190615
    terminal={}
    possible=0
    for p in range(1,max(by_parent)+1):
        bit=1<<(p-1)
        dest={bit} if allowed&bit else set()
        for m in by_parent[p]:
            if m&~possible==0:
                dest.update(expand(m,terminal))
        if dest:
            terminal[p]=dest
            possible|=bit
    assert len(terminal)==200 and sum(map(len,terminal.values()))==546

    masks,_=corpus.read_square_masks()
    upper_area=squared_area(allowed)
    roots=[m for m in masks if m&~possible==0 and squared_area(m)<=upper_area]
    assert len(roots)==2144
    boards={}
    for root in roots:
        area=squared_area(root)
        side=isqrt(area)
        assert side*side==area
        for final in expand(root,terminal):
            assert not final&~allowed and squared_area(final)==area
            boards[final]=side
    assert len(boards)==1024
    solutions={}
    for n in range(60,161):
        required=((1<<n)-1)^fixed
        hit=base["exact_cover"](required,boards)
        if hit is not None:
            solutions[n]=[format(m,"x") for m in hit]
    assert not solutions
    print(json.dumps({"prefixes":101,"validatedRules":len(rules),"parentLabels":len(terminal),
                      "terminalOptions":sum(map(len,terminal.values())),"eligibleAncestors":len(roots),
                      "distinctAdditionalSquares":len(boards),"solutions":solutions},indent=2))

if __name__=="__main__": main()

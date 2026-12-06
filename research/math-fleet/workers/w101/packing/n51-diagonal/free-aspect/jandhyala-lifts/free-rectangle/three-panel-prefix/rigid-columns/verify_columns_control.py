"""Replay variable-side rigid panel searches against an independent exact grid oracle."""
from functools import lru_cache
from pathlib import Path
import json, random, subprocess

rng=random.Random(673952)
cases=[]
for i in range(100):
    side=3+i%11
    cells=[(0,0,side,side)]
    for _ in range(1+i%7):
        choices=[(j,d) for j,(x,y,w,h) in enumerate(cells) for d,v in enumerate((w,h)) if v>=2]
        if not choices: break
        j,d=rng.choice(choices)
        x,y,w,h=cells.pop(j)
        if d==0:
            c=rng.randrange(1,w);cells.extend([(x,y,c,h),(x+c,y,w-c,h)])
        else:
            c=rng.randrange(1,h);cells.extend([(x,y,w,c),(x,y+c,w,h-c)])
    cases.append((side,[(w,h) for x,y,w,h in cells],True))
for i in range(240):
    side=rng.randrange(3,9)
    pieces=[];area=side*side
    while area and len(pieces)<9:
        sizes=[(a,b) for a in range(1,side+1) for b in range(a,side+1) if a*b<=area]
        a,b=rng.choice(sizes);pieces.append((a,b));area-=a*b
    if not area: cases.append((side,pieces,None))

def exact(s,rectangles):
    full=(1<<(s*s))-1
    @lru_cache(None)
    def go(board,unused):
        if not unused:return board==full
        missing=full^board; low=missing&-missing; pos=low.bit_length()-1
        x,y=pos%s,pos//s
        for i,(a,b) in enumerate(rectangles):
            if not unused>>i&1:continue
            for w,h in {(a,b),(b,a)}:
                if x+w>s or y+h>s:continue
                tile=sum(((1<<w)-1)<<(pos+j*s) for j in range(h))
                if not tile&board and go(board|tile,unused^(1<<i)):return True
        return False
    return go(0,(1<<len(rectangles))-1)

def validate(s,pieces,parts):
    board=set();used=set()
    for part in parts:
        k,x,y,w,h=part.split(",");m=int(k,16);x,y,w,h=map(int,(x,y,w,h))
        assert m and not m&(m-1);i=m.bit_length()-1
        assert 0<=i<len(pieces) and i not in used and sorted((w,h))==sorted(pieces[i])
        assert x>=0 and y>=0 and x+w<=s and y+h<=s
        cells={(x+u,y+v) for u in range(w) for v in range(h)}
        assert not cells&board
        board|=cells;used.add(i)
    assert len(used)==len(pieces) and len(board)==s*s
    return len(board)

inputs=[];answers=[]
for j,(s,tiles,expected) in enumerate(cases):
    actual=exact(s,tuple(tiles))
    if expected is not None: assert actual==expected
    answers.append(actual)
    inputs.append(" ".join(map(str,[j,s,len(tiles),*[v for i,(w,h) in enumerate(tiles) for v in (format(1<<i,"x"),w,h)]])))
proc=subprocess.run(["./rigid-columns","2000000"],input="\n".join(inputs)+"\n",text=True,capture_output=True,check=True)
lines=proc.stdout.splitlines(); assert len(lines)==len(cases)
checked=0
for i,(s,tiles,_) in enumerate(cases):
    index,nodes,status,*tails=lines[i].split()
    assert int(index)==i and status in ("witness","exhausted") and (status=="witness")==answers[i]
    if answers[i]:
        checked+=validate(s,tiles,[z for z in tails if "," in z])
print(json.dumps({"cases":len(cases),"positive":sum(answers),"negative":len(cases)-sum(answers),
                  "all_positive_cells_replayed":checked,"min_side":min(c[0] for c in cases),
                  "max_side":max(c[0] for c in cases),"seed":673952}))

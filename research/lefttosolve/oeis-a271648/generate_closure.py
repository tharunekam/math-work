"""Emit finite closure witnesses; the Lean verifier checks their semantics."""
from pathlib import Path
from transfer import graph, colored_next, events, WHITE


def vec(xs):
    return "#[" + ",".join(map(str,xs)) + "]"


def packed(xs,width):
    return hex(sum(x << (i*width) for i,x in enumerate(xs)))


def main():
    states, _, _ = graph()
    index = dict(zip(states,range(len(states))))
    marks = sorted(set().union(*(colors for parity,colors in states)))
    ident = {m:i for i,m in enumerate(marks)}
    parity_of = {m:parity for parity,colors in states for m in colors}
    assert all(parity_of[m]==p for p,colors in states for m in colors)
    def demand(k): return "none" if k==WHITE else f"some ({k}:Int)"
    def mdata(m):
        u,v,r,c=m
        return f"⟨{u},{v},[{','.join(map(demand,r))}],[{','.join(map(demand,c))}]⟩"
    def decode_event(k):
        if k==0:return None
        return (k-1)//5-1,(k-1)%5-1
    # Independently record the four labelled guesses. The reference transfer
    # groups these by event; assert the union agrees for every colored state.
    def dest(m,odd,event,flag):
        u,v,rr,cc=m
        er=flag//2;ec=flag%2
        nr,nc=u+er,v+ec
        if nr>3 or nc>3:return None
        rows=[k if k==WHITE else k-1 for k in rr]
        cols=[k if k==WHITE else k-1 for k in cc]
        row=WHITE if er else -u
        col=WHITE if ec else -v
        rd=WHITE if er else -u+(1 if (odd-u)%2 else -1)
        cd=WHITE if ec else -v+(1 if (odd-v)%2 else -1)
        if event is None:
            if rd!=col:return None
        else:
            i,j=event
            if i>=len(rows) or j>=len(cols):return None
            if i>=0 and rows[i]!=col:return None
            if j>=0 and cols[j]!=row:return None
            if i>=0:del rows[i]
            if j>=0:del cols[j]
            if j<0:rows.append(rd)
            if i<0:cols.append(cd)
        if len(rows)>4 or any(k<=-nc for k in rows) or any(k<=-nr for k in cols):return None
        return nr,nc,tuple(rows),tuple(cols)
    coded=[]
    for m in marks:
        p=parity_of[m]; size=len(m[2])
        pos={ev:i for i,ev in enumerate(events(size))}
        ref=colored_next(1-p,m)
        row=[]
        for k in range(26):
            ev=decode_event(k)
            ds=[dest(m,1-p,ev,j) for j in range(4)]
            assert {s for s in ds if s is not None} == (set(ref[pos[ev]]) if ev in pos else set())
            row.extend(0 if s is None else 1+ident[s] for s in ds)
        coded.append(packed(row,7))
    dfast=[]
    for p,colors in states:
        row=[]
        for k in range(26):
            ev=decode_event(k)
            new=frozenset(m2 for m in colors for j in range(4) if (m2:=dest(m,1-p,ev,j)) is not None)
            row.append(1+index[(1-p,new)] if new else 0)
        dfast.append(packed(row,9))
    def lists(xs):return "#[\n  "+",\n  ".join(xs)+"\n]"
    body=["import Scanner","import TransferData","", "namespace OeisA271648.Closure","open OeisA271648.Scanner",""]
    body.extend([
        "def markData : Array Mark := "+lists([mdata(m) for m in marks]),
        "def markOddBits : Nat := "+packed([1-parity_of[m] for m in marks],1),
        "def colorRows : Array Nat := "+lists(coded),
        "def subsets : Array (List Nat) := "+lists(["["+",".join(str(ident[m]) for m in sorted(xs))+"]" for _,xs in states]),
        "def nextOddBits : Nat := "+packed([1-p for p,_ in states],1),
        "def dfaRows : Array Nat := "+lists(dfast),
        "end OeisA271648.Closure"])
    dst=Path(__file__).parent/"lean"/"ClosureData.lean"
    dst.write_text("\n\n".join(body)+"\n")
    print(len(marks),"colored states; start color",ident[(0,0,(),())],"start DFA",index[(0,frozenset({(0,0,(),())}))])


if __name__=="__main__":
    main()

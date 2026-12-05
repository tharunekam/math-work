"""Exact minimum omitted labels satisfying the saturated endpoint constraints at q=32."""
from pathlib import Path
from collections import Counter
import json
from replay import trace_line


def main():
    D=list(map(int,trace_line(32,0x409)))
    V=1023
    E=sorted(x*5%V for x in D)
    xs=D+E
    C=Counter((d-e)%V for d in D for e in E)
    sat=[r for r in range(1,V//2+1) if r%33 and C[r]==C[V-r]==3]
    out=[]
    for a,b in [('D','D'),('D','E'),('E','D'),('E','E')]:
        pools={'D':D,'E':E}
        diffs={x-y for x in pools[b] for y in pools[a]}
        rows=[r for r in sat if r not in diffs or V-r not in diffs]
        assert all(r in diffs or V-r in diffs for r in rows)
        label_mask=[]
        for i,x in enumerate(xs):
            mods={min((x-y)%V,(y-x)%V) for j,y in enumerate(xs) if j!=i}
            label_mask.append(sum(1<<j for j,r in enumerate(rows) if r in mods))
        dp={0:()}
        for i,mask in enumerate(label_mask):
            for already,chosen in list(dp.items()):
                extended=already|mask
                if extended not in dp or len(dp[extended])>len(chosen)+1:
                    dp[extended]=chosen+(i,)
        W=dp[(1<<len(rows))-1]
        out.append(dict(endpoints=a+b,deficient_sign_pairs=len(rows),minimum_omissions_satisfying_rows=len(W),
                        deletion_labels=[('D' if i<32 else 'E',xs[i]) for i in W]))
    return out

if __name__=='__main__':print(json.dumps(main(),indent=2))

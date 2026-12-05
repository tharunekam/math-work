"""Cross-check the native cardinality solver on unconstrained small fixtures."""
import json
import random
import subprocess
import sys


def check(binary):
    rng=random.Random(4712)
    positive=negative=0
    for case in range(500):
        n=rng.randrange(5,18)
        f=rng.randrange(1,4)
        k=rng.randrange(0,7)
        rows=[]
        items=[]
        for p in [3,5,7,11,13,17][:rng.randrange(1,7)]:
            m=rng.randrange(2,7)
            labels=[rng.randrange(m) for _ in range(n)]
            classes=[[i for i,x in enumerate(labels) if x==t] for t in range(m)]
            classes.sort(key=lambda x:(-len(x),x))
            rows.append(classes)
            kept=[v for v in classes if len(v)>f]
            items.append((p,kept))
        def brute(i,live,budget):
            if len(live)<=f*budget:return True
            if i==len(rows) or budget==0:return False
            return brute(i+1,live,budget) or any(
                brute(i+1,live.difference(c),budget-1) for c in rows[i])
        answer=brute(0,set(range(n)),k)
        lines=[f"{n} {f} {len(items)}"]
        for p,classes in items:
            lines.append(f"{p} {len(classes)}")
            for c in classes:lines.append(" ".join(map(str,[len(c),*c])))
        out=subprocess.check_output([binary,str(k),"-2","-2"],input="\n".join(lines)+"\n",text=True)
        assert int(out.split()[3])==answer
        positive+=int(answer)
        negative+=int(not answer)
    print(json.dumps(dict(seed=4712,cases=positive+negative,positive=positive,negative=negative)))


if __name__=="__main__":check(sys.argv[1])

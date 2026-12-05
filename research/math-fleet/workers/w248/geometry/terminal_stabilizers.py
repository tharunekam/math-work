import json
import sys
from pathlib import Path

def subgroup_certificate(n,sphere):
    def mul(x,y):
        a,b,c,d=x; e,f,g,h=y
        return ((a*e+b*g)%n,(a*f+b*h)%n,(c*e+d*g)%n,(c*f+d*h)%n)
    def inv(x):
        a,b,c,d=x;return (d,-b%n,-c%n,a)
    identity=(1,0,0,1)
    sphere=set(map(tuple,sphere));best=None
    for g in sorted(sphere):
        allowed={mul(inv(g),h) for h in sphere}
        groups={frozenset([identity])}; todo=list(groups)
        while todo:
            k=todo.pop()
            for a in allowed-k:
                new=set(k)|{a};bad=False
                while True:
                    products={mul(x,y) for x in new for y in new}
                    if not products<=allowed:bad=True;break
                    if products<=new:break
                    new|=products
                fk=frozenset(new)
                if not bad and fk not in groups:groups.add(fk);todo.append(fk)
        local=max(groups,key=len)
        if best is None or len(local)>best[0]:best=(len(local),g,sorted(local))
    return best

if __name__ == "__main__":
    rows = json.loads(Path(sys.argv[1]).read_text())["rows"]
    for row in rows:
        top = row["last_signed_matrices"]
        order, base, subgroup = subgroup_certificate(row["n"], top)
        assert order == row["maximum_stabilizer_order"]
        assert row["order"] // order == row["minimum_action_size"]
        print(row["n"], row["diameter"], len(top), order, row["minimum_action_size"])

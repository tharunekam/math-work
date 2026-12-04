"""Exact internal-length projection and constant-turn path test for partition 3+10."""
from collections import Counter
from thirteen_multi_algebra import rows,graph,angular_coordinates,model,unary,test
from thirteen_two_eleven import hall

def path_component(ns,b):
    visited=set()
    for i in range(13):
        if i in visited:continue
        C=[i];visited.add(i)
        for j in C:
            for k in ns[j]:
                if k not in visited:visited.add(k);C.append(k)
        if len(C)!=10:continue
        if any(len(ns[j])>2 for j in C):return False
        angles={b[ns[j][0]] for j in C if len(ns[j])==2}
        assert 0 not in angles
        return len(angles)==1
    assert False
def run():
    c=Counter()
    for J,K,b,r,sz in rows('thirteen_three_ten_ranks.txt'):
        assert sz==(3,10)
        ns=graph(J,K)[1]
        if path_component(ns,b):
            c['ten-site circular path']+=1;continue
        n=len(set(b))-1;assert n<=2
        raw=angular_coordinates(J,K,b);eqs=model(r,raw)
        if eqs is None:c['incompatible']+=1;continue
        if not eqs:eqs=hall(r,raw)
        left=unary(eqs) if n==1 else test(eqs)
        assert left==[],(J,K,b)
        c['unary' if n==1 else 'binary']+=1
    print(dict(c),flush=True)
    assert c=={"ten-site circular path":8,"binary":69,"unary":4}
if __name__=='__main__':run()

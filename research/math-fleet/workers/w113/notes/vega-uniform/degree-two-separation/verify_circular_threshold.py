"""Exact circular coloring of the sharp twenty-vertex threshold example."""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
import json

ROOT=Path(__file__).resolve().parent
def circular_edge(x,y,p,q):
    d=(x-y)%p
    return q<=d<=p-q

def homomorphism(rows,p,q):
    """Backtrack all target labels, fixing the first vertex by cyclic symmetry."""
    n=len(rows)
    active=(1<<n)-1
    colors=[-1]*n
    target=[sum(1<<j for j in range(p) if circular_edge(i,j,p,q)) for i in range(p)]
    domains=[(1<<p)-1]*n
    domains[0]=1
    nodes=0
    def solve(remaining):
        nonlocal nodes
        nodes+=1
        if not remaining:
            return colors.copy()
        v=min((i for i in range(n) if remaining>>i&1),
              key=lambda i:(domains[i].bit_count(),-(rows[i]&remaining).bit_count(),i))
        options=domains[v]
        while options:
            bit=options&-options
            options-=bit
            color=bit.bit_length()-1
            updates=[]
            consistent=True
            neighbors=remaining&rows[v]
            while neighbors:
                b=neighbors&-neighbors
                neighbors-=b
                j=b.bit_length()-1
                old=domains[j]
                new=old&target[color]
                if new!=old:
                    updates.append((j,old));domains[j]=new
                if not new:
                    consistent=False
                    break
            if consistent:
                colors[v]=color
                answer=solve(remaining^(1<<v))
                if answer is not None:
                    return answer
                colors[v]=-1
            for j,old in reversed(updates):
                domains[j]=old
        return None
    result=solve(active)
    return result,nodes

def main():
    origin=ROOT/"sharp-ghosts.json"
    doc=json.loads(origin.read_bytes())
    rows=doc["row_masks"]
    assert len(rows)==20 and sum(r.bit_count() for r in rows)==130
    for i,r in enumerate(rows):
        assert not (r>>i&1)
        for j,s in enumerate(rows):
            assert (r>>j&1)==(s>>i&1)
    code=lambda i,L:(4*i+int(L))%10
    for i in range(5):
        for j in range(5):
            for a in (False,True):
                for b in (False,True):
                    normal=(i-j)%5 in (1,4)
                    extra=(a and not b and j==(i+2)%5) or (b and not a and i==(j+2)%5)
                    assert circular_edge(code(i,a),code(j,b),10,3)==(normal or extra)
    coloring=[code(i//2,False) for i in range(10)]+[code(i//2,i%2==0) for i in range(10)]
    assert all(circular_edge(coloring[i],coloring[j],10,3)
               for i,r in enumerate(rows) for j in range(20) if r>>j&1)
    assert all((coloring[i]//3)!=(coloring[j]//3) for i,r in enumerate(rows) for j in range(20) if r>>j&1)
    rank_pair_tests=0
    for k in range(1,25):
        info=[]
        for i in range(5):
            for rank in range(1,k+1):
                plus=sum(1<<(((i+1)%5)*k+j) for j in range(rank))
                minus=sum(1<<(((i-1)%5)*k+j) for j in range(rank-1,k))
                mask=plus|minus
                assert mask.bit_count()==k+1
                info.append((i,rank,(2*k*i+k-rank)%(5*k),mask))
        assert len({x[2] for x in info})==5*k
        for i,h,x,mask in info:
            for j,r,y,other in info:
                normal=(i-j)%5 in (1,4)
                ordered=((j-i)%5==2 and r>h) or ((i-j)%5==2 and h>r)
                is_edge=circular_edge(x,y,5*k,k+1)
                assert is_edge==(normal or ordered)
                if is_edge: assert (mask&other)==0
                rank_pair_tests+=1
    result,nodes=homomorphism(rows,13,4)
    assert result is None and nodes==234858
    ratios=[Fraction(p,q) for p in range(1,21) for q in range(1,21)
            if 3<=Fraction(p,q)<Fraction(10,3)]
    assert max(ratios)==Fraction(13,4)
    print(json.dumps(dict(source_sha256=sha256(origin.read_bytes()).hexdigest(),
               verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
               vertices=20,edges=65,template_order=10,template_pair_checks=100,
               general_rank_cases=24,general_rank_ordered_pair_checks=rank_pair_tests,
               explicit_circular_coloring=coloring,
               failed_target={"p":13,"q":4,"search_states":nodes,"fixed_vertex":0,"fixed_color":0},
               largest_lower_ratio_with_numerator_at_most_20=str(max(ratios)),
               circular_chromatic_number="10/3"),sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    main()

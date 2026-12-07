"""Enumerate the full affine quotient on the two saturated media and the three common B–maximum pairs."""
import itertools,json
from collections import Counter
from pathlib import Path
from quotient23 import add,neg,mask,canon,D,E,L,lines_only
ROOT=Path(__file__).resolve().parent

def vectors(q):return [i for i in range(27) if q>>i&1]

def cover(T,rows):
    if not T:return []
    possible=[r for r in rows if r&T==r];options=min(([r for r in possible if r>>a&1] for a in vectors(T)),key=len)
    for r in options:
        nxt=cover(T^r,possible)
        if nxt is not None:return [r,*nxt]
    return None

def main():
    w=1;G=[]
    for u in [1,2]:
        for v,t in itertools.product(range(1,27),repeat=2):
            cols=[u,v,t];g=[]
            for n in range(27):
                val=0
                for i,coef in enumerate(cols):
                    for _ in range((n//3**i)%3):val=add(val,coef)
                g.append(val)
            if len(set(g))==27:G.append(g)
    assert len(G)==864;seen=set();stats=Counter();cases=[];allq=set(range(27));full=mask(allq)
    for h3 in itertools.combinations(range(1,27),3):
        if h3 in seen:continue
        orb={tuple(sorted(g[x] for x in h3)) for g in G};seen.update(orb);holes=(0,*h3);T=full^mask(holes);hsum=0
        for x in holes:hsum=add(hsum,x)
        fixed=mask([add(hsum,w),add(hsum,neg[w])]);mult=len(orb);stats['all_representatives']+=1;count=Counter();sample=None
        if fixed&T==fixed:
            count['A_B_pair_possible']=1
            As=list(lines_only(T^fixed));opt=[e for e in E[w] if e&T==e and not(e&fixed)]
            for other in itertools.combinations(opt,3):
                if sum(other).bit_count()!=6:continue
                m=0
                for e in other:m=add(m,neg[add(*vectors(e))]);
                if m and canon(m)!=w:continue
                count['candidate_three_pair_lines']+=1
                rem=T^(fixed|sum(other));triples=[mask(x) for x in itertools.combinations(vectors(rem),3) if canon(add(add(x[0],x[1]),x[2]))==w]
                for block in As:
                    if any((a&b).bit_count()>1 for a in other for b in block):continue
                    b=cover(rem,[k for k in triples if all((k&l).bit_count()<=1 for l in block)])
                    if b is None:continue
                    count['two_medium_feasible_three_pairs']+=1
                    if sample is None:sample={'A_B_pair':fixed,'three_maximum_B_pairs':other,'seven_A_triples':block,'five_B_triples':b}
                    break
        if sample:stats['feasible_point_sets']+=mult
        cases.append({'holes':holes,'orbit_size':mult,'counts':dict(count),'one_compatible_layout':sample})
    assert len(seen)==2600;out={'q_direction_of_medium':w,'stabilizer_order':len(G),'counts':dict(stats),'cases':cases};(ROOT/'two-medium-quotient.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(dict(stats),len(cases),flush=True)
if __name__=='__main__':main()

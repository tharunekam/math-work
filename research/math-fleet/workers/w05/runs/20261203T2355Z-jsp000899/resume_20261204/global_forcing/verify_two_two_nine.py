"""Internal angular and rank exclusions for the (2,2,9) diameter forest."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
import sympy as sp

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parent/'matching_rigidity'))
import thirteen_multi_algebra as algebra
import thirteen_path_three as pivots
import thirteen_path_projected as projected
from thirteen_multi_algebra import graph,angular_coordinates,model,trigpoly,x,y,z
from thirteen_two_eleven import hall,substitute
from two_two_nine_boxes import prove


@lru_cache(None)
def possible(p,v):
    if p.is_zero:
        return True
    if p.degree()==0:
        return False
    p=p.sqf_part()
    removable=sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)
    p=p.exquo(p.gcd(removable))
    upper=sp.Rational(1,4) if v==x else sp.Rational(3,5)
    return p.count_roots(0,upper)>0


def rows():
    for line in (ROOT/'two_two_nine_ranks.txt').read_text().splitlines():
        kind,payload,tag,value=line.split()
        if kind=='shape':
            J=tuple(map(int,payload.strip(',').split(',')))
            K=tuple(i for i in range(13) if int(value)>>i&1)
            assert tag=='removed' and len(K)==3
            ns=graph(J,K)[1]
            visited=set()
            sizes=[]
            for i in range(13):
                if i in visited:
                    continue
                part=[i]
                visited.add(i)
                for j in part:
                    for k in ns[j]:
                        if k not in visited:
                            visited.add(k)
                            part.append(k)
                sizes.append(len(part))
            assert sorted(sizes)==[2,2,9]
        else:
            assert kind=='word' and tag=='ranks' and len(value)==156
            labels=tuple(map(int,payload))
            ranks={(i,t):tuple(map(int,value[2*(6*i+t-1):2*(6*i+t-1)+2]))
                   for i in range(13) for t in range(1,7)}
            yield J,K,labels,ranks


def signed_eight(ns,labels):
    for start in range(13):
        stack=[(start,)]
        while stack:
            path=stack.pop()
            if len(path)<8:
                stack.extend(path+(w,) for w in ns[path[-1]] if w not in path)
                continue
            signs=[]
            turns=[]
            for a,b,c in zip(path,path[1:],path[2:]):
                signs.append((b-a)%13 < (c-a)%13)
                i,j=sorted((ns[b].index(a),ns[b].index(c)))
                turns.append(tuple(sorted(labels[w] for w in ns[b][i:j])))
            if len(set(signs))==len(set(turns))==1:
                return path
    return None


def check(J,K,labels,ranks):
    _,ns,good,arcs,triples,_,_=graph(J,K)
    assert len(good)==7 and len([b for b in labels if b])==7
    if signed_eight(ns,labels):
        return 'signed eight',None
    raw=angular_coordinates(J,K,labels)
    n=len(set(labels)-{0})
    eqs=model(ranks,raw)
    if eqs is None:
        return 'interval conflict',None
    reduced=False
    if n==3:
        pairs={tuple(sorted(labels[j] for j in group))
               for t,group in arcs if len(group)==2 and ranks[t]==(3,3)}
        if pairs and pairs<={(1,1),(1,2)}:
            pair=sorted(pairs)[0]
            raw=substitute(raw,pair)
            n=2
            reduced=True
            eqs=model(ranks,raw)
            if eqs is None:
                return 'angle sum conflict',None
        else:
            descriptions={((labels[l],tuple(labels[j] for j in middle),labels[h]),ranks[t])
                          for t,l,h,middle in triples}
            if {((1,(2,),1),(3,3)),((1,(3,),1),(2,2))}<=descriptions:
                return 'sine contradiction',None
            pivot=pivots.find(eqs)
            if pivot is None:
                return 'open ternary',None
            _,row,branches=pivot
            if set(branches)=={(x,3*y*z-1,z-y),(x,y*z-1,-y-z)}:
                variable=x
            elif set(branches)=={(z,3*y*y+1,-2*y),(z,y*y-1,-2*y)}:
                variable=z
            else:
                return 'open ternary',None
            if projected.check(variable,[u for u in eqs if u!=row])==[]:
                return 'project '+str(variable),None
            return 'open ternary',None
    check_roots=algebra.unary if n==1 else algebra.test
    assert n in (1,2)
    if check_roots(eqs)==[]:
        return ('angle sum and ranks' if reduced else 'fixed ranks'),None
    residual=check_roots(eqs+hall(ranks,raw))
    if residual==[]:
        return 'rank counts',None
    if n==2 and residual and all(not p.is_zero and p.gens==(x,) for _,p in residual):
        stats,bad=prove(residual,raw,ranks,possible)
        if not bad:
            return ('angle sum and boxes' if reduced else 'binary boxes'),stats
    return 'open '+str(n),None


def main():
    # A fresh process uses the corrected seven-subangle abscissa in *both*
    # projection engines. The retained y,z variables use their wider bounds.
    algebra.possible=possible
    algebra.factors.cache_clear()
    pivots.trigpoly=trigpoly
    pivots.facts.cache_clear()
    projected.trigpoly=trigpoly
    projected.possible=possible
    projected.substituted.cache_clear()
    stats=Counter()
    shapes=Counter()
    raw_counts=Counter()
    residual=[]
    for J,K,labels,ranks in rows():
        raw_counts[len(set(labels)-{0})]+=1
        shapes[J,K]+=1
        reason,boxes=check(J,K,labels,ranks)
        stats[reason]+=1
        if reason.startswith('open'):
            residual.append((J,K,labels))
        if boxes:
            print('real fibers',J,K,''.join(map(str,labels)),boxes)
    print('shapes and words',len(shapes),sum(shapes.values()),flush=True)
    print('angle counts',sorted(raw_counts.items()))
    print('word exclusions',sorted(stats.items()))
    print('unresolved words',residual)
    assert len(shapes)==12 and sum(shapes.values())==84 and not residual


if __name__=='__main__':
    main()

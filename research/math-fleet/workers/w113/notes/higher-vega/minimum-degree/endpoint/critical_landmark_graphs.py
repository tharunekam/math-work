"""Enumerate the small regular landmark graphs using only exact finite operations."""
from collections import Counter,defaultdict
from itertools import combinations
from math import comb

def vertex_colors(rows):
    n=len(rows);out=[]
    for a,row in enumerate(rows):
        vals=tuple(sorted((row&other).bit_count() for b,other in enumerate(rows) if b!=a and not row>>b&1))
        out.append(vals)
    return out


def isomorphic(left,right):
    n=len(left);u=vertex_colors(left);v=vertex_colors(right)
    if sorted(u)!=sorted(v):return False
    used=set();matched={}
    def extend():
        if len(matched)==n:return True
        def possible(i):
            return [j for j in range(n) if j not in used and u[i]==v[j] and
                    all((left[i]>>p&1)==(right[j]>>q&1) for p,q in matched.items())]
        i,opts=min(((k,possible(k)) for k in range(n) if k not in matched),key=lambda a:len(a[1]))
        for j in opts:
            matched[i]=j;used.add(j)
            if extend():return True
            used.remove(j);del matched[i]
        return False
    return extend()


def regular_triangle_free(n,d):
    rows=[0]*n;catalog=defaultdict(list);traces=0
    def visit(j):
        nonlocal traces
        if j==n:
            traces+=1
            fingerprint=tuple(sorted(vertex_colors(rows)))
            block=catalog[fingerprint]
            if not any(isomorphic(rows,r) for r in block):
                block.append(rows[:])
            return
        need=d-rows[j].bit_count()
        if need<0:return
        classes=defaultdict(list)
        for v in range(j+1,n):
            if rows[v].bit_count()<d and not (rows[v]&rows[j]):
                classes[rows[v]].append(v)
        parts=list(classes.values())
        if need>sum(map(len,parts)):return
        def choose(k,required,picked):
            if required==0:
                for v in picked:
                    rows[j]|=1<<v;rows[v]|=1<<j
                if all(d-(n-j-2)<=rows[v].bit_count()<=d for v in range(j+1,n)):
                    visit(j+1)
                for v in picked:
                    rows[j]^=1<<v;rows[v]^=1<<j
                return
            if k==len(parts):return
            part=parts[k]
            for h in range(min(required,len(part))+1):
                choose(k+1,required-h,picked+part[:h])
        choose(0,need,[])
    visit(0)
    return sorted(r for group in catalog.values() for r in group),traces


def independence_labels(rows,d):
    n=len(rows)
    return [sum(1<<i for i in s) for s in combinations(range(n),d) if
            all(not rows[i]>>j&1 for i,j in combinations(s,2))]


def analyze(rows,d):
    n=len(rows);labels=sorted(independence_labels(rows,d));full=(1<<n)-1;types=set(labels)
    tri=[(a,b,full^a^b) for a,b in combinations(labels,2) if not a&b and full^a^b in types and b<full^a^b]
    adj=[sum(1<<j for j,b in enumerate(labels) if a&b==0) for a in labels]
    return dict(rows=rows,landmark_types=len(labels),partition_triangles=len(tri),
                type_edges=sum(v.bit_count() for v in adj)//2,
                triangle_free_type_graph=not tri,degree_profile=dict(sorted(Counter(a.bit_count() for a in adj).items())))


def reduce_signature(rows,d):
    from itertools import combinations_with_replacement
    n=len(rows)
    types=set(independence_labels(rows,d));initial=len(types);rounds=[]
    while True:
        removed=sorted(B for B in types if any(
            not (B>>i&1) and not any((T>>i&1) and not (T&B) for T in types)
            for i in range(n)))
        if not removed:break
        rounds.append(removed);types.difference_update(removed)
    possible=set(rows).issubset(types)
    pair=None
    if possible and d==4:
        pair=next((s for s in combinations_with_replacement(range(n),6)
                   if all(sum((B>>i)&1 for i in s)==2 for B in types)),None)
    full=(1<<n)-1
    cycle=next(xs for xs in combinations(range(n),6) if all(sum((rows[v]>>w)&1 for w in xs)==2 for v in xs))
    assert len({tuple((rows[v]>>w)&1 for w in cycle) for v in cycle})==6
    parts=sum(1 for a,b in combinations(sorted(types),2) if not (a&b) and full^a^b in types and b<(full^a^b))
    return dict(initial_types=initial,induced_six_cycle=cycle,allowed_types=sorted(types),removed_in_rounds=rounds,
                positive_landmarks_possible=possible,six_witness=pair,allowed_type_triangles=parts)

if __name__=='__main__':
    import json
    results={}
    for d in (2,4):
        graphs,count=regular_triangle_free(3*d,d)
        results[d]=dict(exhaustive_leaf_count=count,classes=[dict(**analyze(r,d),**reduce_signature(r,d)) for r in graphs])
        print('degree',d,'leaves',count,'graphs',len(graphs),'triangle_free_type_graphs',[(k,g['landmark_types']) for k,g in enumerate(results[d]['classes']) if g['triangle_free_type_graph']],flush=True)
    from pathlib import Path
    Path('critical-landmark-census.json').write_text(json.dumps(results,sort_keys=True,separators=(',',':'))+'\n')

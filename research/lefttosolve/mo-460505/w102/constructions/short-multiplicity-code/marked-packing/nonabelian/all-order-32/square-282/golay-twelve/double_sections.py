"""Exhaust the t=4 H sections using the three forced complete two-maximum hosts."""
import itertools,json
from collections import Counter,deque
from pathlib import Path
import numpy as np
from section_checks import C,MAX,SEC
from pair_hosts import ordinary,cap
ROOT=Path(__file__).resolve().parent

def as_ray(n):return [(n//3**i)%3 for i in range(6)]
def code(v):return sum(int(x)*3**i for i,x in enumerate(v))
def canon(v):return min(code(v%3),code((-v)%3))

def main():
    sections=json.loads((ROOT/'pair-host-options.json').read_bytes());board_list=[tuple(r) for s in sections for r in s];N=len(sections[0]);assert all(len(s)==N for s in sections)
    index={r:i for i,r in enumerate(board_list)};rays=sorted(set(n for r in board_list for n in r));vec=np.array(list(map(as_ray,rays))).T
    gen=[]
    for h in json.loads((ROOT/'three-maxima-stabilizer.json').read_bytes())['stabilizer_matrices']:
        h=np.array(h);mapping=dict(zip(rays,map(canon,(h@vec).T)));gen.append(tuple(index[tuple(sorted(mapping[x] for x in r))] for r in board_list))
    init=tuple(range(3*N));G={init};queue=deque([init]);
    while queue:
        now=queue.popleft()
        for h in gen:
            new=tuple(h[i] for i in now)
            if new not in G:G.add(new);queue.append(new)
    assert len(G)==432
    seen=bytearray(N**3);V=set(map(int,json.loads((ROOT/'golay-support.json').read_bytes())['triple_partitions']));
    marks=set(C);matrices=[];stats=Counter();examples={};labels=Counter();all_edges=[set(itertools.combinations(q,2)) for q in board_list];all_occ=[ordinary(q) for q in board_list];
    def permits(B,other):
        P=marks|other
        if not cap(P):return False
        occupied=set();edges=set().union(*(all_edges[k] for k in B))
        for i in B:
            if all_occ[i]&occupied:return False
            occupied.update(all_occ[i]);
        for pair in itertools.combinations(sorted(P),2):
            if pair in edges or not set(pair)&MAX:continue
            u,w=SEC[pair]
            if u in occupied or w in occupied:return False
            occupied.add(u);occupied.add(w)
        return True
    for i,j,k in itertools.product(range(N),repeat=3):
        number=(i*N+j)*N+k
        if seen[number]:continue
        B=(i,N+j,2*N+k);orb=set()
        for g in G:
            a,b,c=sorted((g[B[0]],g[B[1]],g[B[2]]));orb.add((a*N+(b-N))*N+(c-2*N))
        for z in orb:seen[z]=1
        stats['host_orbits']+=1
        qs=[set(board_list[u]) for u in B]
        if any(len(x&y)!=1 for x,y in itertools.combinations(qs,2)):continue
        more=set.union(*qs)-marks
        if len(more)>4 or not permits(B,more):continue
        stats['feasible_partial_orbits']+=1
        if len(more)==4:extras=[()]
        else:assert len(more)==3;extras=[(v,) for v in sorted(V-more)]
        valid=[]
        for e in extras:
            if e and not permits(B,more|set(e)):continue
            valid.append(e)
        if not valid:continue
        stats['extendible_host_orbits']+=1;stats['labeled_sections']+=len(orb)*len(valid);labels[len(more)]+=len(orb)*len(valid)
        if len(more) not in examples:examples[len(more)]={'known_marks':sorted(more|set(valid[0])),'three_hosts':[board_list[u] for u in B]}
        matrices.append([number,len(orb),valid])
    assert all(seen);data={'raw_three_host_combinations':N**3,**stats,'count_by_number_of_required_extra_marks':dict(labels),'examples':examples,'representatives':[r for r in matrices]};(ROOT/'four-interior-sections.json').write_text(json.dumps(data,separators=(',',':'))+'\n');print({k:v for k,v in data.items() if k!='representatives'})
if __name__=='__main__':main()

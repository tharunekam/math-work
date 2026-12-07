"""Enumerate bounded gap representatives for all words outside the universal exterior family."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import argparse
import json
from verify_all_index_exterior import RING

BASE = Path(__file__).resolve().parent

def subseq(short,long):
    it=iter(long)
    return all(v in it for v in short)


def words_for(E, forbidden):
    applicable = [(w,m) for w,m in forbidden if E&m==m]
    if not applicable:
        return None
    smallest = min(w for w,m in applicable if len(w)==min(len(v) for v,_ in applicable))
    banned = set(w for w,m in applicable)
    banned = {w for w in banned if not any(v!=w and subseq(v,w) for v in banned)}
    cand=set()
    def extend(k, prefix):
        if k==len(smallest):
            return
        a,b = [v for v in range(3) if v!=smallest[k]]
        choices = [(),(a,),(b,),(a,b),(b,a)]
        for gap in choices:
            word=prefix+gap
            if any(subseq(w,word)for w in banned):
                continue
            cand.add(word)
            extend(k+1,word+(smallest[k],))
    extend(0,())
    maximal=[]
    for v in sorted(cand,key=lambda w:(-len(w),w)):
        if not any(subseq(v,m) for m in maximal):
            maximal.append(v)
    return dict(avoid=smallest, minimal_seeds=sorted(banned), total=len(cand), maximal=maximal)


def base_obstructions(ordinary=False):
    raw=(BASE/('original-three-colour-complement.json' if ordinary else 'original-circular-domains.json')).read_bytes()
    forbidden=set()
    data=json.loads(raw)['minimal_exclusions' if ordinary else 'minimal_obstructions']
    items=[(tuple(j//3 for j in (0,3,6,1,4,7,2,5) if m>>j&1),m>>8) for m in data]
    if not ordinary:items.extend([((0,2,1,0,2,1,0),85),((0,2,1,0,2,1),117)])
    if ordinary:items.append(((0,2,1,0,2),127))
    for word, exterior in items:
        for reflect in (False,True):
            s=-1 if reflect else 1
            seq=word[::-1] if reflect else word
            for add in range(6):
                w=tuple((s*v+add)%3 for v in seq)
                E=sum(1<<((s*j+add)%6 if j<6 else 6+(j+add)%2)
                      for j in range(8) if exterior>>j&1)
                forbidden.add((w,E))
    return sorted(forbidden)


def graph(word,E):
    n=len(word)
    ext=[j for j in range(8)if E>>j&1]
    adj=[set() for _ in range(n+len(ext))]
    def edge(i,j):
        adj[i].add(j);adj[j].add(i)
    for j in range(n):
        for k in range(j):
            if word[j]==(word[k]+1)%3:edge(j,k)
    for k,v in enumerate(ext):
        for a in range(n):
            if v<6 and word[a]==v%3:edge(n+k,a)
        for j,w in enumerate(ext[:k]):
            if w in RING[v]:edge(n+j,n+k)
    return adj


def colors_if_acyclic(G, ordinary=False):
    N=len(G)
    adj=[sum(1<<j for j in nbr)for nbr in G]
    def pop(x):
        while x:
            k=x&-x;x-=k;yield k.bit_length()-1
    def visit(rem,masks,paths):
        if not rem:
            return [next(j for j,m in enumerate(masks)if m>>i&1) for i in range(N)]
        candidates=sorted(pop(rem),key=lambda i:(sum(bool(mask&adj[i])for mask in masks),
                                                   (adj[i]&~rem).bit_count(),len(G[i])),reverse=True)
        v=candidates[0]
        for c in range(3 if rem!=(1<<N)-1 else 1):
            if masks[c]&adj[v]:continue
            incoming=masks[(c-1)%3]&adj[v];outgoing=masks[(c+1)%3]&adj[v]
            dest=outgoing
            for j in pop(outgoing):dest|=paths[j]
            if not ordinary and dest&incoming:continue
            new=list(paths);new[v]=dest
            for j in range(N):
                if (incoming>>j)&1 or (paths[j]&incoming):new[j]|=dest|(1<<v)
            m=list(masks);m[c]|=1<<v
            ans=visit(rem^(1<<v),m,new)
            if ans is not None:return ans
        return None
    return visit((1<<N)-1,[0]*3,[0]*N)


def no_directed_cycle(graph_, colors):
    left=set(range(len(graph_)))
    while left:
        removable={v for v in left if not any(colors[v]==(colors[w]+1)%3 for w in graph_[v]&left)}
        if not removable:return False
        left-=removable
    return True


def verify(original):
    from itertools import groupby
    from verify_full_face_collar import ORIGINAL_SHA, read
    from verify_original_circular_spectrum import groetzsch_rows, proper_orientations
    raw=(BASE/'all-index-partial-word-maps.json').read_bytes()
    data=json.loads(raw)
    physical=read(original,ORIGINAL_SHA)
    hosts=physical['host_Vega13_rows']
    first=json.loads((BASE/'all-index-exterior-replay.json').read_bytes())
    ordinary_source=json.loads((BASE/'original-circular-spectrum-replay.json').read_bytes())
    assert ordinary_source['model_adjacency_rows']==groetzsch_rows()
    certified={}
    source_table=((False,(0,2,1,0,2,1,0),85,[2,6,4,2,10,4,5,0,12,1,8]),
                  (False,(0,2,1,0,2,1),117,[8,9,7,8,4,7,0,10,6,2,5]),
                  (True,(0,2,1,0,2),127,[5,10,6,5,2,1,3,9,11,7,4,8]))
    for ordinary,word,e,image in source_table:
        graph_=graph(word,e);n=len(graph_);bits=[sum(1<<j for j in r) for r in graph_]
        assert all(hosts[image[k]]>>image[j]&1 for k,ns in enumerate(graph_)for j in ns)
        color_count = proper_orientations((1<<n)-1,bits,4 if ordinary else 3)
        assert color_count == {85:[56,0],117:[24,0],127:[7332,0]}[e]
        if ordinary:
            assert proper_orientations((1<<n)-1,bits,3)==[0,0]
        for omitted in range(n):
            keep=[v for v in range(n) if v!=omitted]
            sub=[{j for j,w in enumerate(keep)if w in graph_[v]} for v in keep]
            sol=colors_if_acyclic(sub,ordinary)
            assert sol is not None and all(sol[v]!=sol[w] for v,ns in enumerate(sub) for w in ns)
            assert ordinary or no_directed_cycle(sub,sol)
        certified[e]=dict(vertices=n,edges=sum(map(len,graph_))//2,proper_fixed_first=color_count[0],
                           acyclic_colourings=0,positive_vertex_deletions=n,physical_Vega13_map=image)
    counts={}
    for ordinary,key in ((False,'Andrasfai'),(True,'ordinary')):
        seeds=base_obstructions(ordinary);observed=0;words=0;top=0;edges=0
        for e in range(256):
            record=words_for(e,seeds)
            # Without an applicable seed this exterior alone admits a universal colouring on all cores.
            category=first['classification_by_mask'][str(e)]
            allowed=category!='4' if ordinary else category in ('A_i','A_(i+1)')
            assert (record is None)==allowed
            if record is None:
                assert str(e) not in data[key]
                continue
            observed+=1;words+=record['total']
            wanted={tuple(w) for w in record['maximal']}
            supplied=data[key][str(e)]
            assert len(wanted)==len(supplied)
            assert wanted=={tuple(map(int,w)) for w in supplied}
            for w in wanted:
                phi=supplied[''.join(map(str,w))]
                # Consecutive occurrences of one letter have equal open neighbourhoods.
                reduced=w if ordinary else tuple(c for c,g in groupby(w))
                gr=graph(reduced,e)
                assert len(gr)==len(phi)
                if ordinary:
                    assert all(0<=v<3 for v in phi)
                    assert all(phi[v]!=phi[j]for v,ns in enumerate(gr)for j in ns)
                else:
                    assert all(0<=v<8 for v in phi)
                    assert all(3<=(phi[v]-phi[j])%8<=5 for v,ns in enumerate(gr) for j in ns)
                edges+=sum(map(len,gr))//2
                top+=1
        counts[key]=dict(distinct_seed_presentations=len(seeds),exterior_masks=observed,
                         bounded_words=words,maximal_words=top,original_edge_images=edges)
    assert (counts['Andrasfai']['bounded_words'],counts['Andrasfai']['maximal_words'])==(14345,552)
    assert (counts['ordinary']['bounded_words'],counts['ordinary']['maximal_words'])==(732,48)
    return dict(original_sha256=ORIGINAL_SHA,original_graph_witnesses=certified,bounded_search=counts,
                source_sha256={f:sha256((BASE/f).read_bytes()).hexdigest()for f in (
                'all-index-partial-word-maps.json','original-circular-domains.json','all-index-exterior-replay.json',
                'original-circular-spectrum-replay.json','original-three-colour-complement.json')})

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--original',type=Path,default=BASE.parent/'vega16-support-certificates.json')
    print(json.dumps(verify(p.parse_args().original),indent=2))

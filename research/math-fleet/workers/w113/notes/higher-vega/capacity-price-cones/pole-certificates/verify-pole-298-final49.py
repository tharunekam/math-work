"""Check physical inequalities and exact equality on the entire rank-14 residual generator hull."""
from pathlib import Path
import json,gzip,sys
import numpy as np


def cliques(mat):
    ids=np.flatnonzero(np.diag(mat)==0)
    neighbors={int(k):{int(j) for j in ids if j!=k and mat[k,j]==0} for k in ids}
    answer=[]
    def extend(path,candidates,removed):
        if not candidates and not removed:
            if path:answer.append(sorted(path))
            return
        pivot=max(candidates|removed,key=lambda k:len(candidates&neighbors[k]))
        for v in list(candidates-neighbors[pivot]):
            extend(path|{v},candidates&neighbors[v],removed&neighbors[v])
            candidates.remove(v);removed.add(v)
    extend(set(),set(neighbors),set())
    return sorted(answer)


def balanced(weights,graph):
    live=weights.sum(0)>0
    groups={}
    for k in np.flatnonzero(live):
        groups.setdefault(tuple(graph[k,live]),[]).append(k)
    classes=list(groups.values())
    if len(classes)!=5:return False
    reps=[c[0] for c in classes];cycle=graph[np.ix_(reps,reps)]
    if not all(cycle.sum(1)==2) or cycle.trace()!=0:return False
    return (all(np.all(graph[np.ix_(a,b)]==cycle[i,j])
                for i,a in enumerate(classes) for j,b in enumerate(classes))
            and all(np.all(5*weights[:,c].sum(1)==weights.sum(1)) for c in classes))


def main(source,certs):
    graph_source=json.loads((source/'original.json').read_bytes())
    V=np.array(graph_source['V'],dtype=np.int64); W=V.sum(1)
    G=np.array([[m>>i&1 for i in range(16)] for m in graph_source['G']],dtype=np.int64)
    original_omitted=set(json.loads((certs/'pole-298-averaged-strict.json').read_bytes())['omitted'])
    joint=json.loads((certs/'pole-298-joint-strict.json').read_bytes())
    missing=original_omitted-{r['ray'] for r in joint['cases']}
    previous=json.loads(gzip.decompress((certs/'pole-298-extended-deletion.json.gz').read_bytes()))
    missing-={r['ray'] for r in previous}
    pack=json.loads(gzip.decompress((certs/'pole-298-final49-equality.json.gz').read_bytes()))
    root=pack['root'];assert sorted(missing)==root['rays'] and len(missing)==49
    guard=np.concatenate((np.eye(16,dtype=np.int64),np.array(graph_source['rows'],dtype=np.int64)))
    assert np.all(V[sorted(missing)]@guard[[26,36]].T==0)
    on_face=(V@guard[[26,36]].T==0).all(1)
    assert int(on_face.sum())==5134
    # An explicit nonzero 14x14 integer minor modulo a prime verifies the lower rank.
    mat=V[sorted(missing)].copy()%1009
    rank=0
    for c in range(16):
        hits=np.flatnonzero(mat[rank:,c])
        if not len(hits):continue
        j=rank+int(hits[0]);mat[[rank,j]]=mat[[j,rank]];row=mat[rank]*pow(int(mat[rank,c]),-1,1009)%1009
        for j in range(rank+1,len(mat)):mat[j]=(mat[j]-mat[j,c]*row)%1009
        rank+=1
    assert rank==14
    ref={tuple(z['ids']):z for z in pack['refinements']};assert not pack['open']
    work=[(root['rays'],root['policies'],root['zero_cliques'])]; count=0;total=0;tests=0;labels=set()
    while work:
        ids,policies,stored=work.pop();ww=V[ids]
        R=np.zeros((len(ids),len(ids)),dtype=np.int64)
        for vectors in policies:
            h=np.array(vectors,dtype=np.int64)
            assert h.shape==ww.shape and np.all(h>=0) and np.all(h<=2*ww) and np.all(h.sum(1)==W[ids])
            a=4*np.outer(W[ids],W[ids])-25*h@G@h.T
            assert np.all(a>=0);R+=a;total+=1;tests+=len(ids)*(len(ids)+1)//2
        expected=sorted(sorted(ids[k] for k in c) for c in cliques(R))
        assert expected==sorted(sorted(q) for q in stored)
        count+=1
        for c in expected:
            if balanced(V[c],G):labels.add(tuple(c));continue
            sub=ref.pop(tuple(c)); assert len(c)<len(ids)
            work.append((sub['ids'],sub['policies'],sub['zero_subcliques']))
    assert not ref
    return dict(residual_rays=len(missing),rank=rank,face_generators=int(on_face.sum()),
                conditional_regions=count,physical_selector_assignments=total,
                physical_pair_checks=tests,terminal_balanced_generator_sets=len(labels),
                every_equality_locus_physically_balanced=True)


if __name__=='__main__':
    print(json.dumps(main(*map(Path,sys.argv[1:])),indent=2))

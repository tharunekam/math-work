"""Independently replay the shared dictionary of sample-227 fixed-seed certificates."""
import argparse, base64, gzip, hashlib, json, runpy
from collections import Counter
from itertools import combinations, product
from pathlib import Path

ROOT=Path(__file__).resolve().parent
SHA='c8013807240ef7b098a55d881462340e22e7cbd3e2feb6a29ac15cbaf7a6d5e7'
ORDER='eed64137710d7f2c9c59de6d0c5daca6fe7ff98bbcb856ad5f3ea74cbb6a285e'
N=4212
def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(',',':')).encode()
def sha(data):
    return hashlib.sha256(data).hexdigest()
def mask(ids):
    b=bytearray((N+7)//8)
    for i in ids:b[(i-1)//8]|=1<<((i-1)%8)
    return base64.b64encode(b).decode()
def pack(expanded):
    data=json.loads(expanded.read_bytes())
    assert data['sample']==227 and data['orbit']==0 and data['signed_placements']==N
    as_bytes={canonical(q['witness']) for q in data['excluded']}
    dictionary=sorted(as_bytes)
    pos={v:i+1 for i,v in enumerate(dictionary)}
    labels=[0]*N
    for r in data['excluded']:
        i=r['case_id']-1
        assert 0<=i<N and labels[i]==0
        labels[i]=pos[canonical(r['witness'])]
    return {'labels':labels,'witnesses':[json.loads(w) for w in dictionary]}

def run(inputs,cert,expanded,other,partition_path):
    # read_case independently reconstructs the bare table from Git-hash-checked
    # factorization 393 and the catalogue row. It applies no host assignment.
    mod=runpy.run_path(str(ROOT/'sample-227-stabilizer.py'))
    rows,D=mod['read_case'](inputs);encode=mod['encode']
    catalog=json.loads((inputs/'rigid-bose-screen.json').read_bytes())['survivors'][227]
    neg=[mod['sum_label'](x,x)for x in range(2187)]
    small=[[mod['sum_label'](a,b)for b in range(81)]for a in range(81)]
    def add(x,y):return 27*small[x//27][y//27]+small[x%27][y%27]
    def sub(x,y):return add(x,neg[y])
    def proj(x):return min(x,neg[x])
    def line(x,y):
        assert x!=y and x and y
        return {x,y,proj(add(x,y)),proj(sub(x,y))}
    pg=[x for x in range(1,2187)if x==proj(x)];ix={x:i for i,x in enumerate(pg)}
    a,b,c=catalog['specification'][0];ph=catalog['phases']
    points=[encode(rows[i]+[(ph[i]+j)%3])for i,j in ((a,0),(b,0),(c,1))]
    hole=proj(add(points[0],add(points[1],points[2])))
    G={proj(sub(x,y))for x,y in combinations(points,2)}|{hole}
    used={proj(d)for d,t in D.items()if t}|{proj(t)for t in D.values()if t}
    assert len(used)==144 and len(G)==4
    seen=set(G);options=[]
    for candidate in pg:
        if candidate in seen:continue
        H=G|{candidate}|set().union(*(line(g,candidate)for g in G))
        seen|=H
        if 1 in H or H&used!=G:continue
        for a,v in product(H-G,G-{hole}):
            GA=line(hole,a);GV=line(v,a);S=H-(G|GA|GV)
            assert len(S)==4
            if any(1 in line(x,y)-{x,y}for x,y in combinations(S,2)):continue
            options.append((v,a,GA-{a},GV-{v},S))
    assert len(seen)==1093
    options.sort(key=lambda opt:opt[:2])
    order=[[ix[v],ix[a],sa,sv] for v,a,*_ in options for sa,sv in product(range(2),repeat=2)]
    assert len(order)==N and sha(canonical(order))==ORDER
    if expanded:
        data=pack(expanded)
        source=json.loads(expanded.read_bytes())
        assert all(order[r['case_id']-1]==r['placement']for r in source['excluded'])
        compressed=gzip.compress(canonical(data),compresslevel=9,mtime=0)
        cert.write_bytes(compressed)
    else:data=json.loads(gzip.decompress(cert.read_bytes()))
    labels,proofs=data['labels'],data['witnesses']
    assert len(labels)==N and set(labels)==set(range(len(proofs)+1))
    excluded=[i for i,j in enumerate(labels,1)if j]
    remaining=[i for i,j in enumerate(labels,1)if not j]
    assert sha(canonical(excluded))==SHA
    if other is not None:
        assert json.loads(other.read_bytes())['excluded_ids']==excluded
    counts=Counter();steps=0;closed_pairs=0;shared_triples=0
    def nonlinear(T,seed):
        return (len(seed)==3 and len(set(seed))==3 and
                any((d:=sub(x,y))in T and T[d]!=add(seed[0],add(seed[1],seed[2]))
                    for x,y in combinations(seed,2)))
    def replay(T,seed,fragment):
        p=list(dict.fromkeys(seed));S=set(p)
        for x,y,z in fragment['joins']:
            assert x in S and y in S and x!=y and z not in S
            d=sub(x,y)
            assert d in T and sub(T[d],add(x,y))==z
            S.add(z);p.append(z)
        assert p==fragment['pts']
        return p
    for case in excluded:
        v,a,GA,GV,S=options[(case-1)//4];sa,sv=order[case-1][2:]
        T=D.copy()
        def assign(d,t):
            assert T.setdefault(d,t)==t and T.setdefault(neg[d],t)==t
        for group,t in [(GA,neg[a]if sa else a),(GV,neg[v]if sv else v),(S,0)]:
            for d in group:assign(d,t)
        proof=proofs[labels[case-1]-1];kind=proof['type'];counts[kind]+=1
        first=[0,120,729];second=[1823,1860,1741]
        assert nonlinear(T,first) and nonlinear(T,second)
        X=replay(T,first,proof['first']);steps+=len(proof['first']['joins'])
        if kind=='first-seed-oversized':
            assert len(X)==28
            continue
        assert kind=='forced-nonnative-line-with-native-hole'
        Y=replay(T,second,proof['second']);steps+=len(proof['second']['joins'])
        C=proof['common']
        assert len(C)==3 and len(set(C))==3 and set(C)==set(X)&set(Y)
        # The joint 28-point trace is checked before inserting the forced line.
        U=replay(T,X+Y,proof['joint']);steps+=len(proof['joint']['joins'])
        assert len(U)==28
        shared_triples+=1
        t=add(C[0],add(C[1],C[2]))
        assert t!=0 and t==proof['defect'] and T.get(t)==0
        for x,y in combinations(C,2):assign(sub(x,y),t)
        W=set(proof['small']);seed=proof['small_seed']
        assert len(W)==9 and set(seed)<=W and nonlinear(T,seed)
        for x,y in combinations(W,2):
            d=sub(x,y);assert d in T and sub(T[d],add(x,y)) in W
            closed_pairs+=1
    assert counts=={'first-seed-oversized':54,'forced-nonnative-line-with-native-hole':3013}
    result={'sample':227,'orbit':0,'cases':N,'excluded':len(excluded),'unclassified':len(remaining),
        'encoding':'Base64 of 527 bytes. For case i, zero-based byte (i-1)//8, bit (i-1)%8, least significant bit first.',
        'excluded_mask':mask(excluded),'unclassified_mask':mask(remaining),
        'both_masks_cover_all_4212_exactly_once':True,
        'id_sha256_convention':'SHA-256 of compact JSON of ascending one-based integers',
        'excluded_ids_sha256':sha(canonical(excluded)),'unclassified_ids_sha256':sha(canonical(remaining)),
        'signed_order_sha256':ORDER,'classes':dict(counts),'unique_trace_templates':len(proofs),
        'checked_recorded_join_steps':steps,'joint_28_point_traces_before_line_insertion':shared_triples,
        'checked_small_subspace_pairs':closed_pairs,'compressed_trace_dictionary_sha256':sha(cert.read_bytes()),
        'independent_source_commits':{'node':'9496a8b3b46ccbfc5238ab57e8d3ef162a6c40ee','python':'18dc971a3f8cbc537ffa2a45476955a9335738c7'},
        'original_published_receipt':'80543e5ea3bc4212ae1300648a6e770fd5a0ccea'}
    text=json.dumps(result,indent=2)+'\n'
    if partition_path:
        if expanded:partition_path.write_text(text)
        else:assert json.loads(partition_path.read_bytes())==result
    print(text,end='')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--inputs',type=Path,default=ROOT)
    p.add_argument('--certificate',type=Path,default=ROOT/'sample-227-fixed-seed-traces.json.gz')
    p.add_argument('--expanded',type=Path,help='Rebuild the compact dictionary from the original Node traces')
    p.add_argument('--python-ids',type=Path,help='Compare every ID with the original Python output')
    p.add_argument('--partition',type=Path,default=ROOT/'sample-227-fixed-seed-partition.json')
    args=p.parse_args();run(args.inputs,args.certificate,args.expanded,args.python_ids,args.partition)

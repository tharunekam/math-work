"""Hash and subsume intermediate resolution clauses, then emit positive LRAT chains."""
import argparse, gzip, json
from collections import Counter
from pathlib import Path


def code(literal):
    return 2*(abs(literal)-1) + int(literal > 0)


def bits(mask):
    while mask:
        single = mask & -mask
        yield single.bit_length()-1
        mask ^= single


def mask_for(clause):
    return sum(1 << code(lit) for lit in set(clause))


def augment(cnf, proof, limit):
    original = [None]
    for l in cnf.read_text().splitlines():
        if l and not l.startswith(('c','p')):
            original.append(mask_for(map(int,l.split()[:-1])))
    count = len(original)-1
    even = sum(1 << j for j in range(0,max(m.bit_length() for m in original[1:])+2,2))
    def invert(m): return ((m & even)<<1) | ((m>>1)&even)
    masks=original.copy()
    parents=[None]*len(masks)
    ids={m:i for i,m in enumerate(masks) if i}
    occurs=Counter(b for m in original[1:] for b in bits(m))
    buckets=[[] for _ in range(even.bit_length()+2)]
    def index(m,ident):
        if 0<m.bit_count()<=limit:
            key=min(bits(m),key=occurs.get)
            buckets[key].append((m,ident))
    for i,m in enumerate(masks[1:],1): index(m,i)
    original=dict(enumerate(original));translated={i:i for i in range(1,count+1)}
    inverses={i:invert(m) for i,m in original.items() if i}
    stats=Counter()
    def record(m,a,b):
        if m in ids:
            stats['exact reuse']+=1
            return ids[m]
        if m:
            candidate=None
            for key in bits(m):
                for s,j in buckets[key]:
                    if m & s == s and (candidate is None or s.bit_count()<candidate[0]):
                        candidate=(s.bit_count(),j)
                if candidate is not None and candidate[0]==1: break
            if candidate:
                stats['subsumption']+=1
                return candidate[1]
        j=len(masks); masks.append(m); parents.append((a,b)); ids[m]=j;index(m,j)
        return j
    final=None
    with gzip.open(proof,'rt') if proof.suffix=='.gz' else proof.open() as lines:
        for line in lines:
            fields=line.split()
            if len(fields)<2 or fields[1]=='d':continue
            z=list(map(int,fields));mid=z.index(0,1); ident=z[0];target=mask_for(z[1:mid]);hint=z[mid+1:-1]
            assert hint and ident not in original
            cur=original[hint[-1]]; node=translated[hint[-1]]
            for h in reversed(hint[:-1]):
                earlier=original[h]
                pivot=cur & inverses[h];assert pivot and pivot&(pivot-1)==0
                b=pivot.bit_length()-1;flip=1<<(b^1)
                cur=(cur^pivot)|(earlier^flip)
                other=translated[h]
                if not masks[node]&pivot:
                    stats['drop second']+=1
                elif not masks[other]&flip:
                    stats['drop first']+=1;node=other
                else:
                    node=record((masks[node]^pivot)|(masks[other]^flip),node,other)
                assert masks[node]&cur==masks[node]
            assert cur==target
            original[ident]=target; inverses[ident]=invert(target); translated[ident]=node
            if not target:
                assert masks[node]==0;final=node;break
    assert final is not None
    return count, masks, parents, final, stats


def serialize(count, masks,parents,final,path):
    seen=set();refs=Counter();stack=[final]
    while stack:
        j=stack.pop()
        if j in seen:continue
        seen.add(j)
        if parents[j]:
            for h in parents[j]:
                refs[h]+=1;stack.append(h)
    anchors={i for i in seen if i<=count or refs[i]>1};anchors.add(final)
    main={};length={}
    for j in sorted(seen):
        if parents[j] is None:continue
        a,b=parents[j]
        if (a not in anchors,length.get(a,0))<(b not in anchors,length.get(b,0)):a,b=b,a
        main[j]=(a,b);anchors.add(b);length[j]=1+(length.get(a,0) if a not in anchors else 0)
    signed=lambda b:(1 if b&1 else -1)*(b//2+1)
    new_ids={i:i for i in anchors if i<=count};nextid=count
    hints=0;litcnt=0
    with gzip.open(path,'wt',compresslevel=6) as sink:
        for j in sorted(anchors):
            if j<=count: continue
            k=j;hs=[]
            while True:
                a,b=main[k];hs.append(new_ids[b])
                if a in anchors:
                    hs.append(new_ids[a]);break
                k=a
            nextid+=1;new_ids[j]=nextid
            clause=[signed(x) for x in bits(masks[j])]
            print(nextid,*clause,0,*hs,0,file=sink)
            hints+=len(hs);litcnt+=len(clause)
    return dict(active_binary_nodes=sum(j>count for j in seen),used_inputs=sum(j<=count for j in seen),chain_clauses=nextid-count,antecedents=hints,stored_literals=litcnt)


if __name__=='__main__':
    x=argparse.ArgumentParser(description=__doc__);x.add_argument('cnf',type=Path);x.add_argument('proof',type=Path);x.add_argument('compressed',type=Path);x.add_argument('--limit',type=int,default=3);a=x.parse_args()
    count,masks,parents,final,stats=augment(a.cnf,a.proof,a.limit)
    r=serialize(count,masks,parents,final,a.compressed)
    print(json.dumps({**r,'unique_intermediate_nodes':len(masks)-1-count,'compression_steps':dict(stats),'subset_sizes_le':a.limit},indent=2))

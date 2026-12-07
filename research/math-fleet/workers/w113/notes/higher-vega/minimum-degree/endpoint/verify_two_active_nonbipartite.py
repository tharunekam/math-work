"""Replay interval obstructions to a nonbipartite two-active internal core."""
import itertools
import json
from collections import Counter
from pathlib import Path


def interleave(base,extra):
    for seq in extra:
        for pos in itertools.combinations(range(len(base)+len(seq)), len(seq)):
            ins = dict(zip(pos,seq))
            it = iter(base)
            yield ''.join(ins[i] if i in ins else next(it) for i in range(len(base)+len(seq)))


def words(block):
    return [''.join(p) for p in itertools.permutations(block)
            if all(p.index(c)<p.index(c.lower()) for c in block if c.isupper())]


def physical_rows(word,motif,refined):
    # A signed vector is stored as a sum of coefficients times powers of 256.
    # Every generated coordinate has absolute value < 40: each of at most
    # 13 chronological steps adds a vector of maximum norm 2, followed by
    # one initial or final bound. The packing is therefore injective.
    dim = 8 if refined else 6
    one = 1 << (8*(dim-1))
    V = [1<<(8*j) for j in range(dim-1)]
    X=V[:3]
    P=V[3:5]
    Q=V[5:7]
    rows={-e for e in V}
    for i in range(3):
        j,k=(i+1)%3,(i-1)%3
        rows.update([2*one-X[i],X[i]-X[j]-X[k]+(2 if i==2 else 1)*one])
        if i<2:
            rows.add(P[i]-X[i]+one)
            if refined:
                rows.update([X[i]-P[i]-Q[i], Q[i]-P[i], one-Q[i]])
            else:
                rows.add(X[i]-2*P[i])
    counts=[motif.count(str(i)) for i in range(3)]
    rows.add(sum((len(motif)-2-2*c)*v for c,v in zip(counts,X))+(counts[0]+counts[1])*one)
    lower=[{X[(i-1)%3]} for i in range(3)]
    start={}
    first=[None,None]
    ended=set()
    for ch in word:
        if ch.isdigit():
            i=int(ch)
            gap=one if i in [0,1] else 0
        else:
            tag=ch.upper()
            i='ABCD'.index(tag)%2
            gap=(P if tag in 'AB' else Q)[i]
            if ch.isupper():
                start[tag]=set(lower[i])
                if first[i] is None:
                    first[i]=set(lower[i])
            else:
                lower[i].update(v+X[i]-gap for v in start[tag])
                if refined:
                    if i in ended:
                        both=2*X[i]-P[i]-Q[i]
                        lower[i].update(v+both for v in first[i])
                    ended.add(i)
        j,k=(i+1)%3,(i-1)%3
        lower[j].update(v+gap for v in lower[k])
    for i in range(3):
        roof=X[i]+X[(i-1)%3]
        rows.update(v-roof for v in lower[i])
    return rows


def dictionary(records,dim):
    out=[]
    for divisor,terms in records:
        assert type(divisor) is int and divisor>0
        total=[0]*dim
        keys=set()
        for multiplier,*row in terms:
            assert len(row)==dim and type(multiplier) is int and multiplier>0
            assert all(type(c) is int and abs(c)<40 for c in row)
            for j in range(dim):
                total[j] += multiplier*row[j]
            keys.add(sum(c*(1<<(8*j)) for j,c in enumerate(row)))
        assert total==[0]*(dim-1)+[divisor]
        out.append(keys)
    return out


def main():
    filename=Path(__file__).with_name('two-active-nonbipartite-certificates.json')
    cert=json.loads(filename.read_text())
    first=dictionary(cert['first_stage'],6)
    fine=dictionary(cert['complete_intervals'],8)
    primary=words('ABab')
    extra=words('CDcd')
    assert len(primary)==len(extra)==6
    unresolved=[]
    stat=Counter()
    for motif in ['02102','10210','21021','0120120','1201201','2012012']:
        for w in interleave(motif,primary):
            rows=physical_rows(w,motif,False)
            stat['first_stage_orders']+=1
            if not any(p<=rows for p in first):
                unresolved.append((motif,w))
    assert len(unresolved)==17 and stat['first_stage_orders']==8208
    assert sorted(s+'-'+w for s,w in unresolved)==sorted(cert['refined_original_orders'])
    for motif,base in unresolved:
        for w in interleave(base,extra):
            rows=physical_rows(w,motif,True)
            assert any(p<=rows for p in fine), (motif,w)
            stat['complete_interval_orders']+=1
    assert stat['complete_interval_orders']==72930
    print(json.dumps({'primary_orders':stat['first_stage_orders'],'primary_refinements':len(unresolved),
        'refined_orders':stat['complete_interval_orders'],'first_contradictions':len(first),
        'refined_contradictions':len(fine),'remaining_orders':0},indent=2,sort_keys=True))


if __name__=='__main__':
    main()

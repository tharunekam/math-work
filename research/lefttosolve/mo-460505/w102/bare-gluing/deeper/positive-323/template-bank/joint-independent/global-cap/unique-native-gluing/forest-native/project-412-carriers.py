"""Project 206 triangular obstructions and 206 independently checked membership obstructions through the original 36 required supports.

Usage: python3 project-412-carriers.py rows.bin clauses-206.json canonical-prior-clauses.json membership-cells.json output.json
Decode rows.bin using the pinned decode-native-59984.py.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from struct import Struct
import json
import sys

N = 2187
neg = [0] * N
for x in range(1, N):
    neg[x] = (-x % 3) + 3 * neg[x//3]

@lru_cache(maxsize=65536)
def add(a, b):
    x, power = 0, 1
    while a or b:
        a, u = divmod(a, 3)
        b, v = divmod(b, 3)
        x += (u+v)%3 * power
        power *= 3
    return x

def rep(a):
    return min(a, neg[a])

@lru_cache(maxsize=65536)
def arms(d, t):
    return frozenset((rep(d), rep(add(d,t)), rep(add(d,neg[t]))))

def cell(d,t):
    return N*min(arms(d,t))+t

def pin(file, checksum):
    data = Path(file).read_bytes()
    assert sha256(data).hexdigest() == checksum
    return data

def original_data(j):
    cat=j['catalogue']
    # Catalogued horizontal digits are most significant first; the phase is the units digit.
    rows=[]
    for x in cat['rows']:
        v=0
        for u in x:v=3*v+u
        rows.append(3*v)
    original={1:0}
    supports=[]
    for a,b,c in cat['specification']:
        P=[rows[a]+cat['phases'][a],rows[b]+cat['phases'][b],rows[c]+(cat['phases'][c]+1)%3]
        t=add(add(P[0],P[1]),P[2])
        axes=[rep(add(x,neg[y])) for x,y in combinations(P,2)]
        assert set(axes)==arms(axes[0],t) and len(set(axes))==3
        assert not (set(axes)&original.keys())
        original.update((d,t) for d in axes)
        supports.append(set(axes)|{rep(t)})
    assert len(original)==109 and len(set.union(*supports))==144
    return original,supports

def replay(new, original):
    clauses=[]
    for row in new['records']:
        literals=frozenset(cell(d,t) for d,t in row['extra_signed_families'])
        assert set(row['cells'])==literals and not literals.intersection(cell(d,t) for d,t in original.items())
        table=original.copy()
        for k in literals:
            d,t=divmod(k,N)
            for h in arms(d,t):
                assert table.get(h,t)==t
                table[h]=t
        P=set(row['seed'])
        assert len(P)==3 and len(row['joins'])==25
        for x,y,d,t,z in row['joins']:
            assert x!=y and x in P and y in P and z not in P
            assert rep(add(x,neg[y]))==d and table[d]==t and z==add(t,neg[add(x,y)])
            P.add(z)
        assert len(P)==28
        clauses.append(literals)
    assert len(set(clauses))==len(clauses)==206
    return clauses

def index_clauses(clauses):
    by=defaultdict(list)
    for i,c in enumerate(clauses):by[min(c)].append((i,c))
    def hit(labels):
        for x in labels:
            for i,c in by.get(x,()):
                if c<=labels:return i
        return None
    return hit

def signed_conflict(labels):
    signs={};zs=set();hs=set();distinct_holes={}
    for k in labels:
        d,t=divmod(k,N)
        if t:
            h=rep(t)
            if distinct_holes.get(h,k)!=k:return True
            distinct_holes[h]=k;hs.add(h)
        else:zs.add(d)
        for h in arms(d,t):
            if signs.get(h,t)!=t:return True
            signs[h]=t
    if zs&hs:return True
    for u,v in combinations(zs,2):
        if rep(add(u,v)) in zs or rep(add(u,neg[v])) in zs:return True
    return False

def main():
    rowsfile,proofsfile,priorfile,parentfile,output=sys.argv[1:]
    physical=pin(rowsfile,'1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5')
    proofs=json.loads(pin(proofsfile,'900ff98d95ef0c7e93bfef34e6742fab0e3f5212d47d0962cfac6e5c5a69bc93'))
    prior=json.loads(pin(priorfile,'13500440dd45b8b75c06d725fc118aab3e41ca0a2e1ca3d3ab5f662258d01f4c'))
    original,mark=original_data(proofs)
    base=frozenset(cell(d,t) for d,t in original.items())
    body=replay(proofs,original)
    parent=json.loads(pin(parentfile,'9ea4437b32f482b12ae5a153cca918533ca942ce2fd70884b9b215a6ecdccaad'))
    assert len(parent)==206 and len({tuple(r) for r in parent})==206
    clauses=body+[frozenset(row) for row in parent]
    assert all(len(c)==2 and all(k==cell(*divmod(k,N)) for k in c) for c in clauses[206:])
    assert len(set(clauses))==412
    olds=[frozenset(c) for k in ['older_8453','physical_471','carrier_184'] for c in prior[k]]
    assert len(olds)==9108
    previous=index_clauses(olds)
    current=index_clauses(clauses)
    rows=[];geometries=[];shorts=[];domains=[[] for _ in range(36)];carriers=defaultdict(list);owners={}
    for s,i,*flat in Struct('<BH'+'HH'*13).iter_unpack(physical):
        signs=dict(zip(flat[::2],flat[1::2]))
        assert len(signs)==13 and mark[s]<=signs.keys() and all(original.get(d,t)==t for d,t in signs.items())
        profile=frozenset(cell(d,t) for d,t in signs.items())-base
        assert len(profile)==6
        ix=len(rows);domains[s].append(ix);rows.append((s,i,profile))
        geometries.append(set(signs));shorts.append({d for d,t in signs.items() if not t})
        for z in profile:
            d,t=divmod(z,N)
            if not t:continue
            plane=arms(d,t)|{rep(t)}
            assert len(plane)==4 and len(plane&mark[s])==1
            assert owners.setdefault(z,s)==s
            carriers[z].append(ix)
    assert len(rows)==59984
    direct=[[s,i,hit] for s,i,L in rows if (hit:=current(L)) is not None]
    dead={(s,i) for s,i,_ in direct}
    # Intersection of compulsory carriers supplies conservative unary Horn consequences.
    consequences={}
    for k,ids in carriers.items():
        alive=[rows[i][2] for i in ids if rows[i][:2] not in dead]
        if alive:consequences[k]=set.intersection(*map(set,alive))
    @lru_cache(maxsize=None)
    def close(lit):
        ans={lit};q=[lit]
        for x in q:
            for y in consequences.get(x,()):
                if y not in ans:ans.add(y);q.append(y)
        return frozenset(ans)
    allL=set(consequences)|set.union(*(set(c) for c in clauses))
    root_bad={k:hit for k in sorted(allL) if (hit:=current(close(k))) is not None}
    horn_rows=[]
    for s,i,L in rows:
        if (s,i) in dead:continue
        E=frozenset.union(*(close(k) for k in L))
        if (hit:=current(E)) is not None:horn_rows.append([s,i,hit])
    # For each proposed single assumption, check every compulsory domain bit-for-bit
    # against all 412 forbidden clauses. A domain vanishes only if all its rows fail.
    allDead=dead|{(s,i) for s,i,_ in horn_rows}
    carriersByLabel=defaultdict(lambda:defaultdict(int))
    liveMask=[0]*36
    idsBySupport=[[] for _ in range(36)]
    for s,ids in enumerate(domains):
        for pos,ix in enumerate(ids):
            _,i,L=rows[ix];idsBySupport[s].append(i)
            if (s,i) in allDead:continue
            liveMask[s]|=1<<pos
            E=frozenset.union(*(close(k) for k in L))
            for k in E:carriersByLabel[k][s]|=1<<pos
    def containing(needed,s):
        bits=liveMask[s]
        for k in needed:bits&=carriersByLabel[k].get(s,0)
        return bits
    single_holes=[]
    domain_loss={}
    for a in sorted(set.union(*(set(c) for c in clauses))):
        loss={}
        for s in range(36):
            B=0
            for C in clauses:
                left=C-close(a)
                if len(left)<len(C):B|=containing(left,s)
            if B:
                loss[s]=B.bit_count()
                if B==liveMask[s]:single_holes.append([a,s])
        if loss:domain_loss[a]=loss
    # Generate all pairs of a native-carrier antecedent or a clause literal whose
    # individual proven consequences cover a new positive obstruction together.
    # Keep only pairs surviving the older 9108 conjunctions on the same closure.
    entails=defaultdict(set)
    for k in sorted(allL-root_bad.keys()):
        for v in close(k):entails[v].add(k)
    def roots_for(part):
        lists=[entails[x] for x in part]
        return set.intersection(*lists)
    pairs=set()
    for C in clauses:
        lim=sorted(C);first=lim[0]
        for n in range(1,len(lim)):
            for extra in combinations(lim[1:],n-1):
                part=frozenset((first,*extra))
                lset=roots_for(part);rset=roots_for(C-part)
                for a in lset:
                    for b in rset:
                        if a!=b:pairs.add((min(a,b),max(a,b)))
    @lru_cache(maxsize=None)
    def row_labels(i):
        return frozenset.union(*(close(k) for k in rows[i][2]))
    @lru_cache(maxsize=120000)
    def supported_pair(i,j):
        if i==j:return True
        if rows[i][0]==rows[j][0]:return False
        common=geometries[i]&geometries[j]
        return len(common)<=1 and common<=shorts[i] and common<=shorts[j]
    def previous_local_witness(a,b):
        # A short or uncarried literal need not choose a native row. Keep the assumption
        # itself. For a native long, every realization must choose one of its listed rows.
        for x in carriers.get(a,[None]):
            X=close(a) if x is None else row_labels(x)
            for y in carriers.get(b,[None]):
                if x is not None and y is not None and not supported_pair(x,y):continue
                Y=close(b) if y is None else row_labels(y)
                cube=X|Y
                if previous(cube) is not None or signed_conflict(cube|base):continue
                return [list(rows[x][:2]) if x is not None else None,
                        list(rows[y][:2]) if y is not None else None]
        return None
    computed=[];reasons=Counter()
    for a,b in sorted(pairs):
        D=close(a)|close(b)
        if a in close(b) or b in close(a):reasons['nested']+=1;continue
        if previous(D) is not None:reasons['prior_clause']+=1;continue
        if signed_conflict(D|base):reasons['physical_signed_conflict']+=1;continue
        if a in owners and b in owners and owners[a]==owners[b] and not set(carriers[a]).intersection(carriers[b]):
            reasons['different_rows_of_one_required_host']+=1;continue
        j=current(D)
        assert j is not None
        if any(C<={a,b} for C in clauses):reasons['original_binary']+=1;continue
        witness=previous_local_witness(a,b)
        if witness is None:reasons['no_older_compatible_native_carriers']+=1;continue
        computed.append([a,b,j,*witness])
    result={'specimen':323,'sources':{'native':'29404cd6ed5e1e34980068ddb9c6af26f12ac82e','triangle_clauses':'e294a8709aee185677187433aca022bd61aff4eb','membership_clauses':'78e691532c17e2819a688a5a8fa5e37634d4f1cd','membership_replay':'684cea3bb7a5fe8f17a9121a608fd6c989c70839','prior':'1a67b0d3a0a03cf4e12b2550e9981ec9e2564673'},'native_rows':len(rows),'native_long_antecedents':len(carriers),'physical_obstructions':len(clauses),'triangle_joins_replayed_here':25*len(body),'membership_joins_independently_replayed_in_source':412,'prior_clauses':len(olds),'direct_removed_native':direct,'further_horn_removed_native':horn_rows,'unary_consequence_conflicts':root_bad,'empty_mandatory_supports_under_one_clause_literal':single_holes,'per_literal_support_losses':domain_loss,'binary_pair_candidates':len(pairs),'binary_pair_filtered':reasons,'conditional_binary_consequences':computed,'interpretation':'Each recorded binary assumes both signed roots. Each root that is a native long forces a vector host on its sole incident marked native support. Every carrier in the physical roster must realize each intersected consequence. No claim that all possible independent physical explanations or binary proof routes were exhausted.'}
    Path(output).write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(json.dumps({k:(len(v) if k in ('per_literal_support_losses','conditional_binary_consequences') else v) for k,v in result.items() if k not in ('sources','interpretation')},separators=(',',':')),flush=True)
if __name__=='__main__':main()

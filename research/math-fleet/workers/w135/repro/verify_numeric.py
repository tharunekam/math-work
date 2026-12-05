"""Audit the four W135 proof files directly, with only the Python standard library.

Usage: python3 verify_numeric.py PATH_TO_WORKER_W135

The authoritative type, kernel, and axiom checks are performed by the pinned
upstream Lean workflow. This complementary checker independently decodes the
literal database and reason witnesses embedded in each exact submitted source.
"""
from pathlib import Path
from itertools import combinations
from hashlib import sha256
import argparse, json, re


def verify(candidate, reference, case):
    s = candidate.read_text()
    raw = candidate.read_bytes()
    assert len(raw) == reference['bytes'] and sha256(raw).hexdigest() == reference['sha256']
    def arr(name):
        return [int(x,0) for x in re.search(r'^def '+name+r' : Array Nat := #\[([^\n]*)\]$',s,re.M)[1].split(',') if x]
    def table(k):
        arrays=[(int(i),a) for i,a in re.findall(r'^def '+k+r'(\d+) : Array Nat := #\[([^\n]*)\]$',s,re.M)]
        assert [i for i,_ in arrays] == list(range(len(arrays)))
        result=[]
        for _,a in arrays:result.extend(int(x,0) for x in a.split(',') if x)
        return result
    def unroll(v,width,fuel):
        result=[]
        while v>1 and fuel>0:
            result.append(v % (1<<width));v >>= width;fuel-=1
        assert v==1
        return result
    def parse_encoding(key):
        import functools
        find=lambda pattern:re.search(pattern,s,re.S)
        fu,depth=map(int,find(r'(?:def db|def hints) [^\n]*?'+key+r'Tokens (\d+) [^\n]*?'+key+r'Expand (\d+)').groups())
        first=int(find('def '+key+r'Expand[^\n]*\n.*?if t < (\d+) then').group(1))
        width=int(find('let pair := '+key+r'PairRead [^\n]*?>>> \((\d+)').group(1))//2
        hi_width=int(find(r'def '+key+r'Symbol.*?>>> \((\d+)').group(1))
        lowrad=int(find('let h := '+key+r'Symbol.*?\(h \* (\d+) \+').group(1));width_lo=lowrad.bit_length()-1
        assert lowrad==1<<width_lo
        cuts=arr(key+'Cut'); offsets=arr(key+'Offset')
        alph=table(key+'Hi'); dictionary=table(key+'Pair')
        @functools.lru_cache(maxsize=None)
        def exp(k,dep):
            if k<first:return (k,)
            assert dep>0
            j=k-first; packed=dictionary[j//16]>>(2*width*(j%16))
            lo=packed% (1<<width); hi=(packed>>width)%(1<<width);assert lo<k and hi<k
            return exp(lo,dep-1)+exp(hi,dep-1)
        rows=[]
        for val in table(key):
            orig=[]; fuel=fu
            while val>1:
                assert fuel>0
                code=0
                for n in range(1,len(cuts)):
                    code=2*code+(val&1);val//=2
                    if code<cuts[n]:break
                else:raise ValueError('missing canonical Huffman symbol')
                j=code-offsets[n];assert j>=0
                sym=(alph[j//32]>>(hi_width*(j%32)))% (1<<hi_width)
                token=sym*lowrad+val%lowrad;val//=lowrad
                orig.extend(exp(token,depth));fuel-=1
            assert val==1
            rows.append(orig)
        return rows
    if 'def reasonSet ' in s:
        rows = parse_encoding('lit')
        from functools import lru_cache
        bf=re.search(r'def hints .*?reasonRead (?:\(reasonGroup )?\(i - (\d+)\)',s,re.S);base=int(bf[1])
        first=int(re.search(r'def setExpand.*?if t < (\d+) then',s,re.S)[1])
        w=int(re.search(r'let word := setPairRead.*?>>> \((\d+)\*',s)[1])//2
        levels=int(re.search(r'foldr \(setExpand (\d+)\)',s)[1]); dictionary=table('setPair')
        @lru_cache(maxsize=None)
        def tree(t,d):
            if t<first:return (t,)
            assert d>0
            ix=t-first;word=dictionary[ix//16]>>(2*w*(ix%16));a=word% (1<<w);b=(word>>w)% (1<<w)
            assert a<t and b<t
            return tree(a,d-1)+tree(b,d-1)
        def unpack(word):
            k=word%32;m=(word>>5)%2048;low=word>>16;high=low>>(k*m);out=[]
            for i in range(m):
                assert high
                offset=(high&-high).bit_length()-1
                out.append(((offset-i)<<k)+low% (1<<k));low>>=k;high&=high-1
            assert high==0 and out==sorted(set(out))
            return tuple(j for t in out for j in tree(t,levels))
        sets=[unpack(q) for q in table('reason')]
        if 'def reasonGroup ' in s:
            assert 'filter (fun j => j < i)' in s
            gg=table('groupIndex');wid=int(re.search(r'def reasonGroup .*?>>> \((\d+)\*',s)[1]);ids=[(gg[j//16]>>(wid*(j%16)))% (1<<wid) for j in range(len(rows)-base)]
        else:ids=range(len(rows)-base)
        learned=[];inspections=0
        for offset,g in enumerate(ids):
            i=base+offset; mask=set(rows[i]);h=[];todo=[j for j in sets[g] if j<i];done=False
            while todo:
                before=len(mask);later=[]
                for j in todo:
                    inspections+=1;free=[v for v in rows[j] if v not in mask]
                    if not free:h.append(j);done=True;break
                    if len(free)==1:
                        if (free[0]^1) not in mask:h.append(j);mask.add(free[0]^1)
                    else:later.append(j)
                if done:break
                assert len(mask)>before,(i,len(todo))
                todo=later[::-1]
            assert done,i
            learned.append(h)
    elif 'def litPrefix ' in s:
        rows=parse_encoding('lit'); learned=parse_encoding('reason')
        base=int(re.search(r'def hints \(i : Nat\) [^\n]*?reasonRead \(i - (\d+)',s)[1])
    else:
        lw,maxcl=map(int,re.search(r'def db \(i : Nat\) := unroll (\d+) (\d+)',s).groups())
        hw,maxseq,base,depth=map(int,re.search(r'def hints \(i : Nat\) := \(unroll (\d+) (\d+) \(reasonRead \(i - (\d+)\)\)\)\.foldr \(expand (\d+)\)',s).groups())
        offset=int(re.search(r'if t < (\d+) then t :: tail',s)[1]); pairs=table('pair')
        rows=[unroll(x,lw,maxcl) for x in table('lit')]
        def expand(tok,dep):
            if tok<offset:return [tok]
            assert dep>0
            j=tok-offset
            w=pairs[j//16] >> (2*hw*(j%16));lo=w% (1<<hw);hi=(w>>hw)%(1<<hw)
            assert lo<tok and hi<tok
            return expand(lo,dep-1)+expand(hi,dep-1)
        learned=[sum((expand(t,depth) for t in unroll(x,hw,maxseq)),[]) for x in table('reason')]
    assert len(rows)==base+len(learned) and not rows[-1]
    physical=arr('physical')
    def col(a,b,c):return 256*a+16*b+c
    def aux(t,a,b):return 4096+256*t+16*a+b
    def encode(c,b):return 2*c+int(b)
    legal=set()
    for a,b,c,d in combinations(range(16),4):
        seq=(col(a,b,c),col(a,b,d),col(a,c,d),col(b,c,d))
        for x,y,z in combinations(seq,3):
            for bit in (0,1):legal.add((encode(x,bit),encode(y,1-bit),encode(z,bit)))
    for a,b,c,d,e in combinations(range(16),5):legal.add(tuple(encode(x,0) for x in (col(a,b,c),col(b,c,d),col(c,d,e))))
    for a,b,c,d,e,f in combinations(range(16),6):legal.add(tuple(encode(x,1) for x in (col(a,b,c),col(b,c,d),col(c,d,e),col(d,e,f))))
    for a,b in combinations(range(16),2):
        legal.add((encode(aux(3,a,b),0),encode(aux(2,a,b),0)));legal.add((encode(aux(1,a,b),0),encode(aux(4,a,b),0)))
        for x in range(a+1,b):legal.add((encode(col(a,x,b),0),encode(aux(1,a,b),1)))
        for x,y in combinations(range(a+1,b),2):
            for bit,tag in ((0,3),(1,2)):legal.add((encode(col(a,x,y),bit),encode(col(x,y,b),bit),encode(aux(tag,a,b),1)))
        for x,y,z in combinations(range(a+1,b),3):legal.add((encode(col(a,x,y),1),encode(col(x,y,z),1),encode(col(y,z,b),1),encode(aux(4,a,b),1)))
    units=[(6,7,8,True),(7,8,9,False),(6,7,9,False),(6,8,9,False),(4,5,6,False),(3,4,5,True),(7,9,10,True),(11,12,13,case in ('H1','H2')),(2,4,6,case in ('H1','H3'))]
    actually=[(int(a),int(b),int(c),str(z)=='true') for a,b,c,z in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',re.search(r'^def units : .*$',s,re.M)[0])]
    assert units==actually
    for a,b,c,z in units:legal.add((encode(col(a,b,c),z),))
    assert len(legal)==35753
    for i,row in enumerate(rows[:base]):
        assert tuple(encode(physical[k//2],k%2) for k in row) in legal,(i,row)
    for i,hints in enumerate(learned,base):
        false=set(rows[i])
        for jn,j in enumerate(hints):
            assert 0<=j<i
            assert all((lit^1) not in false for lit in rows[j])
            remain=[v for v in rows[j] if v not in false]
            if len(remain)==0:
                assert jn+1==len(hints)
                break
            assert len(remain)==1
            false.add(remain[0]^1)
        else:raise ValueError(('no conflict',i))
    result = {
        'file_bytes': len(raw),
        'proof_sha256': sha256(raw).hexdigest(),
        'all_geometric_clauses': len(legal),
        'used_geometric_clauses': base,
        'learned_rows': len(learned),
        'checked_hint_references': sum(map(len, learned)),
        'ends_in_empty_clause': not rows[-1],
    }
    if 'def reasonSet ' in s:
        result['candidate_clause_inspections'] = inspections
    prior = reference['independent_replay']
    for key, current in result.items():
        assert prior[key] == current, (case, key, prior[key], current)
    return result


def main():
    if not __debug__:
        raise RuntimeError('Run Python with assertions enabled for this independent replay.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('worker', type=Path)
    parser.add_argument('--include-fallbacks', action='store_true')
    args = parser.parse_args()
    manifest = json.loads((args.worker/'official/inputs.json').read_text())
    for case in ('H1', 'H2', 'H3', 'H4'):
        reference = manifest['items'][case]
        print(json.dumps({'case': case, **verify(args.worker/reference['path'], reference, case)}), flush=True)
    if args.include_fallbacks:
        extras = json.loads((args.worker/'fallback/ordered/inputs.json').read_text())
        for case, reference in extras['items'].items():
            assert reference['submission_status'] == 'not_submitted'
            print(json.dumps({'case': case, 'submission_status': 'not_submitted',
                              **verify(args.worker/reference['path'], reference, case)}), flush=True)



if __name__ == '__main__':
    main()

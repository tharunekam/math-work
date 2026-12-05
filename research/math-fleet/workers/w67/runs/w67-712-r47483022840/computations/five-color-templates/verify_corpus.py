"""Reconstruct all legal labeled five-color templates and replay exact cone certificates."""
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import argparse, collections, ctypes, hashlib, json, struct

def scope():
    colors=range(5)
    words=[x for x in combinations_with_replacement(colors,3) if x[0]!=x[2]]
    plain=list(combinations(colors,3))
    req={q: {tuple(s) for s in combinations(q,3)} for q in combinations_with_replacement(colors,4)}
    forbidden=[w for w in req.values() if all(t in words for t in w)]
    plainbits=[sum(1<<m for m in range(1024) if (m>>i)&1) for i in range(10)]
    active=(1<<1024)-1
    blocked=[]
    for w in forbidden:
        needed=0
        bad=active
        for t in w:
            if t in plain:bad&=plainbits[plain.index(t)]
            else:needed|=1<<words.index(t)
        blocked.append((needed,bad))
    return words,plain,plainbits,blocked

def validate(paths,lib):
    words,plain,flags,blocks=scope()
    api=ctypes.CDLL(str(lib.resolve())).leafcheck
    api.argtypes=[ctypes.c_uint32,ctypes.c_char_p,ctypes.c_size_t,ctypes.c_int]
    api.restype=ctypes.c_int
    base=(1<<1024)-1
    assigns=list(combinations(range(5),2))
    triplepart=[sum(1<<words.index(t) for j,t in enumerate(plain) if m>>j&1) for m in range(1024)]
    pairs=[(1<<words.index((i,i,j)),1<<words.index((i,j,j))) for i,j in assigns]
    total=collections.Counter();missing=[];source=[];seen_codes=set()
    for path in sorted(paths):
        data=path.read_bytes()
        assert data[:6]==b'FIVEv1'
        start,stop,depth=struct.unpack_from('<III',data,6);p=18
        assert 0<=start<stop<=59049 and depth<=24
        source.append([path.name,hashlib.sha256(data).hexdigest(),start,stop])
        for code in range(start,stop):
            assert code not in seen_codes;seen_codes.add(code)
            arcmask=0;temp=code
            for left,right in pairs:
                temp,mod=divmod(temp,3)
                arcmask|=(0,left,right)[mod]
            valid=base
            for need,ban in blocks:
                if arcmask&need==need:valid&=~ban
            total['legal']+=valid.bit_count()
            maximal=valid
            for i,flag in enumerate(flags):
                maximal &= ~((valid & flag)>>(1<<i))
            found=set()
            for _ in range(maximal.bit_count()):
                mask,length=struct.unpack_from('<II',data,p);p+=8
                raw=data[p:p+length];p+=length
                assert len(raw)==length and mask not in found
                found.add(mask)
                if length:
                    assert api(mask,raw,length,depth), (code,mask)
                    total['certified']+=1;total['nodes']+=length
                else:missing.append([code,mask])
            expected=set()
            while maximal:
                lowest=maximal & -maximal
                expected.add(arcmask|triplepart[lowest.bit_length()-1]);maximal^=lowest
            assert found==expected,(code,found^expected)
            total['maximal']+=len(expected)
        assert p==len(data)
    return {'parts':source,'arc_assignments':len(seen_codes),'counts':dict(total),'unresolved':missing,
            'complete_domain':len(seen_codes)==59049,'all_maximal_certified':not missing}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--lib',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True);ap.add_argument('parts',nargs='+',type=Path)
    a=ap.parse_args();doc=validate(a.parts,a.lib);a.out.write_text(json.dumps(doc,separators=(',',':')))
    print(doc['counts'],len(doc['unresolved']),doc['complete_domain'])

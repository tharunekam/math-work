"""Independent full-catalogue physical replay and exact compatible native-pair coverage."""
from array import array
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import base64
import json
import struct
import sys
import zlib
N=2187
S=[[sum(((a//p+b//p)%3)*p for p in [1,3,9,27]) for b in range(81)] for a in range(81)]
def plus(a,b):return S[a%81][b%81]+81*S[a//81][b//81]
neg=[plus(a,a) for a in range(N)]
def axis(x,y):
    d=plus(x,neg[y]);return min(d,neg[d])
def family(d,t):return min(d,axis(0,plus(d,t)),axis(d,t))*N+t
def main():
    w=Path(sys.argv[1]);output=Path(sys.argv[2]);all_chunks=[]
    for start in range(0,25011,5000):
        row=json.loads((w/f'physical-{start:05d}-{min(start+5000,25011):05d}.json').read_text())
        raw=zlib.decompress(base64.b64decode(row['zlib_base64'],validate=True))
        assert len(raw)==row['raw_bytes'] and sha256(raw).hexdigest()==row['raw_sha256']
        all_chunks.append(raw)
    records=b''.join(all_chunks)
    assert sha256(records).hexdigest()=='27157fc879d38c776544016a6f991e6e6ee6826bd626cfc6b0f18a0228df8d1d'
    flags=(w/'physical-6118.bin').read_bytes();raw=(w/'export.groups').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    ids=array('I');ids.frombytes(raw)
    if sys.byteorder!='little':ids.byteswap()
    base=bytearray(len(flags))
    for i,f in zip(ids,flags):
        if f:base[i]|=f
    new=[];cross=0
    for a,b,common,*edges in struct.iter_unpack('<3I12H',records):
        assert base[common]==0 and a<b
        family_keys=[]
        for off,polarity in [(0,1),(6,2)]:
            f,x,y,z,d,t=edges[off:off+6]
            assert 0<=f<3481 and all(v<N for v in (x,y,z,d,t)) and len({x,y,z})==3 and flags[f*N+x]==1
            assert axis(x,y)==d and plus(x,plus(y,z))==t
            u,v=ids[f*N+y],ids[f*N+z]
            assert (u==common and base[v]==polarity) or (v==common and base[u]==polarity)
            family_keys.append(family(d,t))
        assert sorted(family_keys)==[a,b]
        new.append((a,b));cross+=edges[0]!=edges[6]
    assert len(new)==len(set(new))==25011
    bank=(w/'native.bin').read_bytes();assert sha256(bank).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    groups=[[],[]];car=[defaultdict(int),defaultdict(int)]
    for s,ident,*v in struct.iter_unpack('<BH'+'HH'*13,bank):
        if s not in (19,33):continue
        k=int(s==33);table=list(zip(v[::2],v[1::2]));families=frozenset(family(a,t) for a,t in table);idx=len(groups[k])
        groups[k].append((ident,sum(1<<a for a,t in table),sum(1<<a for a,t in table if not t),families))
        for a in families:car[k][a]|=1<<idx
    assert list(map(len,groups))==[515,1648]
    both_families=set(car[0])|set(car[1]);all_left=(1<<len(groups[0]))-1;full=(1<<len(groups[1]))-1
    geo=[]
    for num,m,h,f in groups[0]:
        eligible=0
        for j,(num2,v,sh,f2) in enumerate(groups[1]):
            hit=m&v
            if hit==0 or (hit&(hit-1)==0 and hit&h&sh):eligible|=1<<j
        geo.append(eligible)
    assert sum(x.bit_count() for x in geo)==790317
    old0=json.loads((w/'frozen-9314.json').read_text());assert len(old0)==9314
    # Specific 206 support-19/33 clauses were used in deriving the carrier matrix.
    known206=[q['families'] for q in json.loads((w/'pair-19-33-01.json').read_text())['clauses_on_matched_pairs']]
    carrier=json.loads((w/'carrier-28955.json').read_text())
    cr=zlib.decompress(base64.b64decode(carrier['binary_zlib_base64'],validate=True))
    assert sha256(cr).hexdigest()=='e964edbabc5792a5e409cd24b632e691d1300da589ee85300a9b26e05511b8b2'
    carried=[q[:2] for q in json.loads(cr)];assert len(carried)==28955
    earlier=old0+known206+carried
    def mask_for(cs,req):
        m=full
        for k in req:
            if k not in cs:
                m &= car[1][k]
                if not m:break
        return m
    relevant=[q for q in earlier if set(q)<=both_families]
    old=[]
    for i,(_,_,_,cs) in enumerate(groups[0]):
        exc=0
        for q in relevant:exc|=mask_for(cs,q)
        old.append(geo[i]&exc)
    avail=[a&~b for a,b in zip(geo,old)]
    after=[0]*len(geo);old_binary={tuple(sorted(k)) for k in earlier if len(k)==2};old_unit={k[0] for k in earlier if len(k)==1}
    with_geo=0;with_prior=0;distinct_new=0;carriable=[];useful=[];old_direct=0
    for row,(a,b) in enumerate(new):
        left=car[0][a]|car[0][b]
        right=car[1][a]&car[1][b]
        if right:left=all_left
        physical=prior=0
        while left:
            bit=left&-left;idx=bit.bit_length()-1;left-=bit;cs=groups[0][idx][3]
            q=mask_for(cs,(a,b));physical+=(q&geo[idx]).bit_count();prior+=(q&avail[idx]).bit_count();after[idx]|=q&geo[idx]
        if physical:carriable.append(row);with_geo+=1
        if prior:useful.append(row);with_prior+=1
        if (a,b) in old_binary or a in old_unit or b in old_unit:old_direct+=1
        else:distinct_new+=1
    initial=sum(v.bit_count() for v in geo);previous=sum(v.bit_count() for v in old)
    gross=sum(v.bit_count() for v in after);added=sum((v&w).bit_count() for v,w in zip(after,avail))
    rest=[v&~q for v,q in zip(avail,after)]
    width=(len(groups[1])+7)//8
    leftmask=b''.join(v.to_bytes(width,'little') for v in rest)
    report={'specimen':323,'supports':[19,33],'fragments':3481,'positive_negative_joins_replayed':2*len(new),'unique_two_sign_contradictions':len(new),'cross_fragment_certificates':cross,'same_fragment_certificates':len(new)-cross,'single_family_conflicts':0,'geometrically_eligible_row_pairs':initial,'earlier_raw_clauses':len(old0),'earlier_same_search_binaries':len(known206),'derived_carrier_binaries':len(carried),'earlier_effective_clauses_on_pair_pool':len(relevant),'earlier_blocked_pairs':previous,'physical_witnesses_not_already_in_or_subsumed_by_old_clauses':distinct_new,'directly_preexisting_binary_or_stronger_singleton':old_direct,'witnesses_with_geometric_model_pair':with_geo,'witnesses_with_previously_viable_model_pair':with_prior,'gross_pairs_excluded_by_physical_two_line_test':gross,'additional_distinct_pairs_excluded_beyond_entire_baseline':added,'surviving_native_pairs':initial-previous-added,'support19_rows_with_any_left':sum(bool(x) for x in rest),'support33_rows_with_any_left':int.bit_count(__import__('functools').reduce(int.__or__,rest,0)),'residual_pair_encoding':'515 rows sorted by native ID, each 206 little-endian bytes; bits index 1648 increasing native IDs on support 33','residual_pair_bitmap_sha256':sha256(leftmask).hexdigest(),'residual_pair_bitmap_zlib_base64':base64.b64encode(zlib.compress(leftmask,9)).decode(),'new_physically_eligible_certificate_indices_zlib_base64':base64.b64encode(zlib.compress(b''.join(struct.pack('<I',i) for i in useful),9)).decode()}
    # Native input order is pinned to support followed by increasing native ID.
    assert all([c[0] for c in g]==sorted(c[0] for c in g) for g in groups)
    assert sum(v.bit_count() for v in rest)==report['surviving_native_pairs']
    output.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in report.items() if 'base64' not in k}),flush=True)
if __name__=='__main__':main()

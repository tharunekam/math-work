"""Replay three-join physical contradictions and their exact extent on the residual native pairs."""
from array import array
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import argparse,base64,json,struct,sys,zlib

N=2187
def add(x,y):
    return sum(((x//p+y//p)%3)*p for p in (1,3,9,27,81,243,729))
neg=[add(i,i) for i in range(N)]
def axis(x,y):
    v=add(x,neg[y])
    return min(v,neg[v])
def family(d,t):
    return min(d,axis(0,add(d,t)),axis(d,t))*N+t

def main():
    cmd=argparse.ArgumentParser()
    cmd.add_argument('work',type=Path)
    cmd.add_argument('past',type=int,help='Exclusive upper bound from the verified range')
    cmd.add_argument('output',type=Path)
    a=cmd.parse_args();w=a.work
    previous=json.loads((w/'census-all.json').read_text())
    baseline=zlib.decompress(base64.b64decode(previous['residual_pair_bitmap_zlib_base64'],validate=True))
    assert sha256(baseline).hexdigest()=='2fd76b4556291e21a5e5f3de4e0a3e34a22e5e4054b3912598997d1169a5b8cc'
    residual=[int.from_bytes(baseline[206*i:206*(i+1)],'little') for i in range(515)]
    bank=(w/'native.bin').read_bytes()
    assert sha256(bank).hexdigest()=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    rows=[[],[]];car=[defaultdict(int),defaultdict(int)]
    for mark,original_id,*ds in struct.iter_unpack('<BH'+'HH'*13,bank):
        if mark not in (19,33):continue
        g=int(mark==33);j=len(rows[g]);families=frozenset(family(d,t) for d,t in zip(ds[::2],ds[1::2]))
        rows[g].append((original_id,families))
        for k in families:car[g][k]|=1<<j
    assert [len(g) for g in rows]==[515,1648]
    raw=(w/'export.groups').read_bytes();flags=(w/'physical-6118.bin').read_bytes()
    assert sha256(raw).hexdigest()=='ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93'
    assert sha256(flags).hexdigest()=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    keys=array('I');keys.frombytes(raw)
    if sys.byteorder!='little':keys.byteswap()
    base=bytearray(len(flags))
    for k,v in zip(keys,flags):base[k]|=v
    all_left=(1<<515)-1;all_right=(1<<1648)-1
    full_raw=bytearray();covered=0;hist=defaultdict(int);cross=0;by_range=[];witnesses=set()
    for start in range(0,a.past,64):
        stop=min(start+64,a.past);part=(w/f'three-pairs-{start}-{stop}.bin').read_bytes();full_raw.extend(part);inc=0
        for k,l,m,expected,*line_data in struct.iter_unpack('<4I18H',part):
            steps=[line_data[i:i+6] for i in range(0,18,6)];endpoints=[]
            for sign,(f,x,y,z,d,t) in zip((k,l,m),steps):
                assert 0<=f<3481 and all(0<=v<N for v in (x,y,z,d,t))
                assert flags[f*N+x]==1 and len({x,y,z})==3 and add(x,add(y,z))==t and axis(x,y)==d
                assert all(family(v,t)==sign for v in (axis(x,y),axis(x,z),axis(y,z)))
                endpoints.append((keys[f*N+y],keys[f*N+z]))
            assert start<=steps[-1][0]<stop
            x,u=sorted(endpoints[0],key=lambda t:-base[t]);z,v=sorted(endpoints[2],key=lambda t:-base[t])
            assert base[x]==1 and base[z]==2 and base[u]==base[v]==0 and u!=v and set(endpoints[1])=={u,v}
            signs=tuple(sorted({k,l,m}));assert signs not in witnesses;witnesses.add(signs)
            candidates=0;simultaneous=all_right
            for f in signs:candidates|=car[0][f];simultaneous&=car[1][f]
            if simultaneous:candidates=all_left
            new=0
            while candidates:
                bit=candidates&-candidates;i=bit.bit_length()-1;candidates-=bit
                possible=residual[i]
                for f in signs:
                    if f not in rows[0][i][1]:possible&=car[1][f]
                if possible:new+=possible.bit_count();residual[i]^=possible
            assert new==expected and new>0
            inc+=new;hist[len(signs)]+=1;cross+=len({r[0] for r in steps})>1
        covered+=inc;by_range.append([start,stop,len(part)//52,inc])
    final=b''.join(m.to_bytes(206,'little') for m in residual)
    if a.past==3481:assert final==(w/'three-pairs-residual.bin').read_bytes()
    initial=513500;remaining=sum(x.bit_count() for x in residual);assert covered+remaining==initial
    report={'specimen':323,'support_pair':[19,33],'exterior_anchor_fragment_range':[0,a.past],'positive_and_middle_anchor_range':[0,3481],'starting_eligible_pairs':initial,'further_excluded_pairs':covered,'remaining_pairs':remaining,'positive_certificates':len(witnesses),'replayed_physical_lines':3*len(witnesses),'distinct_families_per_certificate':dict(hist),'cross_fragment_paths':cross,'native19_rows_left':sum(bool(v) for v in residual),'native33_rows_left':int.bit_count(__import__('functools').reduce(int.__or__,residual,0)),'per_exterior_range':by_range,'physical_records_sha256':sha256(full_raw).hexdigest(),'raw_physical_bytes':len(full_raw),'raw_record_format':'little-endian 4I18H = three canonical signed IDs, newly excluded count, three physical lines each f,x,y,z,axis,total','residual_sha256':sha256(final).hexdigest(),'residual_zlib_base64':base64.b64encode(zlib.compress(final,9)).decode()}
    a.output.write_text(json.dumps(report,separators=(',',':'))+'\n')
    print(json.dumps({k:v for k,v in report.items() if 'base64' not in k and k!='per_exterior_range'}),flush=True)
if __name__=='__main__':main()

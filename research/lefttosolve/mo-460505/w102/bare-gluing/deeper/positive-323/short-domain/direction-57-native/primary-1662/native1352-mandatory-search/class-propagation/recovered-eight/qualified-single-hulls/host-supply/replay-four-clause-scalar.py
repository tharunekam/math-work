"""Recheck four bare physical proofs, exact donor signatures and mandatory host intersections."""
import argparse
import base64
import collections
import hashlib
import json
from pathlib import Path
import struct
import zlib

N = 2187
P3 = (1, 3, 9, 27, 81, 243, 729)
def add(a,b):
    return sum(p*((a//p+b//p)%3) for p in P3)
opposite = tuple(add(v,v) for v in range(N))
def direction(x):
    return min(x,opposite[x])
def diff(x,y):
    return direction(add(x,opposite[y]))
def arms(d,t):
    return sorted({direction(d), direction(add(d,t)), direction(add(d,opposite[t]))})
def key(d,t):
    return min(arms(d,t))*N+t
def sha(data):
    return hashlib.sha256(data).hexdigest()
def decode(text):
    return zlib.decompress(base64.b64decode(text))
def read(path):
    return json.loads(path.read_bytes())

def physical_proof(row, native, flags):
    sums=dict(native); inside=set()
    def permit(k):
        d,t=divmod(k,N)
        for e in arms(d,t):
            assert sums.setdefault(e,t)==t
    for k in row['signed']:permit(k)
    def member(m,x):
        return (m,x) in inside or flags[N*m+x]==1
    def exterior(m,x):
        return flags[N*m+x]==2
    histogram=collections.Counter()
    terminal=False
    for op,*v in row['trace']:
        assert not terminal
        histogram[op]+=1
        if op=='join':
            m,x,y,z=v
            assert len({x,y,z})==3 and member(m,x) and member(m,y)
            assert sums[diff(x,y)]==add(z,add(x,y))
            inside.add((m,z))
        elif op=='outside':
            m,x=v;assert member(m,x) and exterior(m,x);terminal=True
        elif op.startswith('cross'):
            a,b,shift,side,w,ss,*tail=v
            assert len(ss)==len(set(ss)) and all(member(a,x) and member(b,add(x,shift)) for x in ss)
            assert ((member(a,w) and exterior(b,add(w,shift))) if side==0 else (member(b,w) and exterior(a,add(w,opposite[shift]))))
            if op=='cross_four':
                assert len(ss)==4 and not tail;terminal=True
                continue
            assert len(ss)==3
            x,y,z=ss;s=add(x,add(y,z));directions=sorted([diff(x,y),diff(x,z),diff(y,z)])
            if op=='cross_line':
                ds,t=tail;assert ds==sorted(set(directions)) and t==s
                for e in ds: assert sums.setdefault(e,t)==t
            else:
                assert op=='cross_physical'
                d,t,m,i,j,k=tail
                assert d in directions and t==s and diff(i,j)==d and add(i,add(j,k))==t
                assert member(m,i) and member(m,j) and exterior(m,k);terminal=True
        else:raise ValueError(op)
    assert terminal
    return histogram

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('geometry','classes','bare_repo','out'):p.add_argument(name,type=Path)
    a=p.parse_args();h=a.geometry/'host-supply';stage=h/'global-short'
    current=read(stage/'clause-horn.json');prior=read(stage/'horn-projection.json')
    assert sha(decode(prior['bitmask_zlib_base64']))==current['frozen_negative']
    live=decode(prior['native_zlib_base64']);assert sha(live)==current['frozen_native']
    bare=dict(tuple(map(int,l.split())) for l in (a.classes/'bare.txt').read_bytes().splitlines());assert len(bare)==109
    physical=bytearray()
    for start in (0,1150,2300,3450):
        shard=read(a.bare_repo/'short-domain'/f'bare-physical-flags-{start}.json')
        data=decode(shard['flags_zlib_base64']);assert sha(data)==shard['sha256'];physical.extend(data)
    overlay=read(a.bare_repo/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json')
    for v in overlay['new_exterior_indices']:
        assert physical[v]!=1;physical[v]=2
    assert len(physical)==3481*N and sha(physical)=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    selected=dict(tuple(map(int,l.split())) for l in (a.geometry/'known.tsv').read_bytes().splitlines())
    assert len(selected)==119 and bare.items()<=selected.items()
    fixed={key(d,t) for d,t in selected.items()}
    assert fixed==set(current['base_signed_closure'])
    archive=a.geometry/'clause-53fde84a64f9a1af057a08742e2c6b34f0371fd9.cache'
    assert sha(archive.read_bytes())==current['raw_ternary_signed_inputs']['53fde84a64f9a1af057a08742e2c6b34f0371fd9']
    corpus=read(archive)['proofs']
    raw=(a.classes/'rows.bin').read_bytes()
    assert sha(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    native={}
    for m,r,*vals in struct.iter_unpack('<BH26H',raw):
        i=m*8192+r
        if (live[i//8]>>(i%8))&1:
            native[i]=tuple(zip(vals[::2],vals[1::2]))
    assert len(native)==16156
    host=read(stage/'host-supply/single-space-implications.json')
    carrierraw=(stage/'host-supply/carriers.u16').read_bytes()
    assert sha(carrierraw)==host['carrier_array_sha256']
    singles={};censusrows=[]
    for kind in ('signed','native'):
        for k,(name,ix,literals) in current[kind+'_exclusions'].items():
            k=int(k);record=corpus[ix];assert record['signed']==literals
            signs=set(literals)-fixed; singles.setdefault(ix,physical_proof(record,bare,physical))
            if kind=='signed':
                axis,total=divmod(k,N);assert total
                for d in arms(axis,total):
                    assert struct.unpack_from('<H',carrierraw,2*(N*d+total))[0]==1
                hosts=sorted(i for i,tab in native.items() if (axis,total) in tab)
                assert hosts and len({tuple(d for d,t in native[i]) for i in hosts})==1
                for i in hosts:
                    assert signs<=set(key(d,t) for d,t in native[i])
                censusrows.append(dict(kind=kind,root=k,all_exact_native_carriers=hosts,ordinal=ix,compelled=sorted(signs-{k})))
            else:
                assert signs<=set(key(d,t) for d,t in native[k])
                censusrows.append(dict(kind=kind,root=k,ordinal=ix,physical_13_cells=native[k]))
    assert len(singles)==4 and len(censusrows)==9
    out=dict(condition='Native 7#1352',prior_mask_sha256=current['frozen_negative'],prior_native_sha256=current['frozen_native'],participating_original_physical_sha256=sha(physical),carrier_array_sha256=sha(carrierraw),complete_physical_proofs={i:dict(proof=corpus[i],replayed_operations=counts) for i,counts in sorted(singles.items())},conditional_results=censusrows)
    a.out.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print([(v['root'],v.get('all_exact_native_carriers')) for v in censusrows],sum(sum(c.values()) for c in singles.values()))
if __name__=='__main__':main()

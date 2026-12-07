"""Independently verify stripped physical witnesses using only bare specimen data and the listed signed assumptions."""
import argparse,array,base64,collections,hashlib,json,struct,sys,zlib
from pathlib import Path
def digest(b):return hashlib.sha256(b).hexdigest()
N=2187
def add(x,y):
    return sum(((x//p+y//p)%3)*p for p in (1,3,9,27,81,243,729))
inv=[add(i,i) for i in range(N)]
def ax(x,y):return min(add(x,inv[y]),add(y,inv[x]))
def signs(k):
    d,s=divmod(k,N)
    a={d,ax(d,s),ax(d,inv[s])}
    assert len(a)==(1 if not s else 3) and d==min(a)
    return {q:s for q in a}
def bare(repo):
    flags=bytearray()
    for start in (0,1150,2300,3450):
        d=json.loads((repo/'short-domain'/f'bare-physical-flags-{start}.json').read_bytes())
        q=zlib.decompress(base64.b64decode(d['flags_zlib_base64']));assert digest(q)==d['sha256'];flags.extend(q)
    overlay=repo/'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'
    for i in json.loads(overlay.read_bytes())['new_exterior_indices']:
        assert flags[i]!=1;flags[i]=2
    assert digest(flags)=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea'
    return flags
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ['signed_proofs','bare_source_directory','classes','original_109']:p.add_argument(n,type=Path)
    a=p.parse_args(); flags=bare(a.bare_source_directory)
    raw=a.classes.read_bytes();assert digest(raw)=='00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981'
    labels=array.array('I');labels.frombytes(raw)
    if sys.byteorder!='little':labels.byteswap()
    original=dict(tuple(map(int,l.split())) for l in a.original_109.read_bytes().splitlines());assert len(original)==109 and digest(a.original_109.read_bytes())=='797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635'
    packed=json.loads(a.signed_proofs.read_bytes());raw=zlib.decompress(base64.b64decode(packed['records_zlib_base64']));assert digest(raw)==packed['records_sha256']
    data=json.loads(raw); totals=collections.Counter()
    for item in data:
        source=dict(original); keys=item['literals'];assert len(keys)>=2 and keys==sorted(set(keys))
        premise=[signs(k) for k in keys]
        used=set()
        for s in premise:
            assert all(d not in source or source[d]==t for d,t in s.items());source.update(s)
        row=item['witness'];off=row['mark']*N;ps=set(row['seeds'])
        assert len(ps)==len(row['seeds']) and all(0<=j<N and flags[off+j]==1 for j in ps)
        for kind,x,y,*arg in row['steps']:
            assert x in ps
            if kind=='transfer':
                assert not arg and labels[off+x]==labels[off+y]
                ps.add(y)
            else:
                assert kind=='join' and y in ps
                z,d,t=arg;assert add(add(x,y),z)==t and len({x,y,z})==3
                dirs={ax(x,y),ax(x,z),ax(y,z)};assert d==ax(x,y) and all(source.get(q)==t for q in dirs)
                used.update(i for i,s in enumerate(premise) if all(s.get(q)==t for q in dirs))
                ps.add(z)
            totals[kind]+=1
        terminal,witness=row['terminal']
        if terminal=='exterior':assert witness in ps and flags[off+witness]==2
        else:assert terminal=='capacity' and len(set(witness))==28 and set(witness)<=ps
        assert used==set(range(len(keys)));totals[terminal]+=1;totals['proofs']+=1
    assert totals['proofs']==packed['families'];print(json.dumps(totals,sort_keys=True))
if __name__=='__main__': main()

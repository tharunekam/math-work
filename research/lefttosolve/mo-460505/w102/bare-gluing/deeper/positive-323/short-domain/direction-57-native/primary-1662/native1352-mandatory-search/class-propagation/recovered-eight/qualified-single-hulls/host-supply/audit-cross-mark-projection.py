"""Independently resolve every new compulsory-host absence from actual signed table bytes."""
import argparse,base64,hashlib,json,struct,zlib
from pathlib import Path
N=2187
def plus(a,b):
    x=0
    for i in (1,3,9,27,81,243,729):x+=((a//i+b//i)%3)*i
    return x
def decode(s):return zlib.decompress(base64.b64decode(s))
def lights(mask):return {i for i in range(len(mask)*8) if mask[i//8]>>(i%8)&1}
def sha(b):return hashlib.sha256(b).hexdigest()
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ("geometry","bank","output","multi"):p.add_argument(k,type=Path)
    a=p.parse_args();hs=a.geometry/"host-supply";j=json.loads(a.output.read_bytes())
    old=json.loads((hs/"native-physical/all-34.json").read_bytes());oldmask=decode(old["bitmask_zlib_base64"])
    oldraw=decode(old["native_zlib_base64"]);eligible=lights(oldraw);assert len(eligible)==16951
    assert sha(oldmask)==j["prior"]
    newraw=decode(j["native_zlib_base64"]);new=lights(newraw)
    assert len(new)==j["native_remaining"] and sha(newraw)==j["native_sha256"]
    neg=[plus(x,x) for x in range(N)];rep=lambda x:min(x,neg[x])
    projections=json.loads((a.geometry/"all-native-meeting-lines.json").read_bytes())["native_marks"]
    original=dict(tuple(map(int,l.split())) for l in (a.geometry.parent/"classes/bare.txt").read_bytes().splitlines())
    compulsory={}
    for m,r in projections.items():
        sr=r["original_signed_cells"];t=sr[0][1]
        assert all(original.get(d)==t for d,s in sr)
        physical={rep(t),*(d for d,s in sr)};assert len(physical)==4 and physical==set(r["support"])
        compulsory[int(m)]=physical
    def arms(k):
        d,t=divmod(int(k),N)
        output={d,rep(plus(d,t)),rep(plus(d,neg[t]))}
        assert len(output)==3 and d==min(output)
        return {(x,t) for x in output}
    confirmed=set(j["physical_signed_keys"]);physical=set().union(*(arms(k) for k in confirmed))
    additional={int(k):v for k,v in j["additional_native_exclusive_long"].items()}
    owners={m:{} for m in range(36)}
    for k,(m,ids) in additional.items():
        pairs=arms(k);axis,total=divmod(k,N)
        pg={rep(total),*(x for x,t in pairs)}
        assert pg & compulsory[m] and len(pg)==4
        for pair in pairs:
            assert pair not in owners[m]; owners[m][pair]=k
    explicit={int(k) for k in json.loads(a.multi.read_bytes())["verified_obstructions"]}
    eliminated=set(explicit);carriers={k:set() for k in additional}; raw=a.bank.read_bytes()
    assert sha(raw)=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    for m,i,*cs in struct.iter_unpack("<BH26H",raw):
        unique=8192*m+i
        if unique not in eligible:continue
        pairs=set(zip(cs[::2],cs[1::2]));assert len(pairs)==13
        if pairs & physical:eliminated.add(unique)
        for pair in pairs & owners[m].keys():
            k=owners[m][pair]
            assert arms(k)<=pairs
            carriers[k].add(i)
    assert new==eligible-eliminated
    for k,(m,ids) in additional.items():
        assert set(ids)==carriers[k] and ids and all(8192*m+i in eliminated for i in ids)
    target=bytearray(oldmask)
    for d,t in set().union(physical,*(arms(k) for k in additional)):
        i=N*d+t;assert not target[i//8]>>(i%8)&1;target[i//8]|=1<<(i%8)
    assert bytes(target)==decode(j["bitmask_zlib_base64"]) and sha(target)==j["bitmask_sha256"]
    print(json.dumps(dict(original_models=len(eligible),removed=len(eliminated),remaining=len(new),
        direct_long=len(confirmed),native_host_long=len(additional),physical_carrier_pairs=sum(map(len,carriers.values())),
        mask_sum=sum(n.bit_count() for n in target),mask_sha256=sha(target),all_held_mark19_survive=all(i in new for i in eligible if i//8192==19)),sort_keys=True))
if __name__=="__main__":main()

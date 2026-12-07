from __future__ import annotations
import argparse
import hashlib
import json
import struct
import sys
import zlib
from base64 import b64decode
from pathlib import Path


def trit_add(left, right, multiplier=1):
    digits = zip(trits(left), trits(right))
    return sum(((a + multiplier*b) % 3)*3**i for i, (a, b) in enumerate(digits))


def trits(x):
    for _ in range(7):
        x, digit = divmod(x, 3)
        yield digit


def axis(x, y):
    return min(trit_add(x, y, -1), trit_add(y, x, -1))


def bits(path):
    doc = json.loads(path.read_bytes())
    b = zlib.decompress(b64decode(doc["bitmask_zlib_base64"]))
    assert len(b) == 597872 and digest(b) == doc["bitmask_sha256"]
    return b


def digest(b):
    return hashlib.sha256(b).hexdigest()


def replay(row, flags, classes, fixed, right, joint, outside_other=False):
    base = 2187 * row["mark"]
    d, total = divmod(row["key"],2187)
    arms = {d,axis(d,total),axis(d,trit_add(0,total,-1))}
    assert min(arms)==d and len(arms)==(3 if total else 1)
    for arm in arms:
        k=2187*arm+total
        assert bool(right[k//8] & (1<<(k%8))) != outside_other
        assert not joint[k//8] & (1<<(k%8))
    table = dict(fixed)
    assert not set(arms).intersection(table)
    table.update(dict.fromkeys(arms,total))
    present=set(row["seeds"])
    assert len(present)==len(row["seeds"]) and all(flags[base+x]==1 for x in present)
    joins=transfers=used=0
    for step in row["steps"]:
        kind,*s=step
        if kind=="transfer":
            x,y=s
            assert x in present
            assert struct.unpack_from("<I",classes,4*(base+x))[0]==struct.unpack_from("<I",classes,4*(base+y))[0]
            present.add(y)
            transfers+=1
        else:
            assert kind=="join"
            x,y,z,arm,t=s
            assert x in present and y in present and z not in (x,y) and x!=y
            assert axis(x,y)==arm and trit_add(trit_add(x,y),z)==t
            sides={axis(x,y),axis(x,z),axis(y,z)}
            assert all(table[a]==t for a in sides)
            used += sides==arms and t==total
            present.add(z)
            joins+=1
    tag,last=row["terminal"]
    assert used
    if tag=="exterior":
        assert last in present and flags[base+last]==2
    else:
        assert tag=="capacity" and len(last)==len(set(last))==28 and set(last)<=present
    return joins,transfers,tag


def main():
    ap=argparse.ArgumentParser(description="Replay native-1426 signed comparisons in original ternary coordinates")
    ap.add_argument("raw",type=Path,help="flags.bin, classes.bin and signs.dat of the checked 1426 ledger")
    ap.add_argument("--outside-other",action="store_true",help="Check the disjoint conditional-only complement of the other donor mask")
    ap.add_argument("right",type=Path);ap.add_argument("prior_joint",type=Path)
    ap.add_argument("packets",type=Path,nargs="+");args=ap.parse_args()
    flags=(args.raw/"flags.bin").read_bytes();classes=(args.raw/"classes.bin").read_bytes()
    assert digest(flags)=="061e0a9d293aec84b640dc43a7e60647198c8ab91e79ad135e1bde98f1feb45b"
    assert digest(classes)=="7c228a945a1cae565300a49f2d88ada045ec575f67d2f7db7718b8cf01273b8b"
    fixed=dict(json.loads((args.raw/"signs.dat").read_bytes()))
    right=bits(args.right);joint=bits(args.prior_joint)
    assert len(fixed)==119
    joined=transfers=oversize=exteriors=0;unique={}
    for path in args.packets:
        r=json.loads(path.read_bytes())
        if "zlib_base64" in r:
            raw=zlib.decompress(b64decode(r["zlib_base64"]))
            assert len(raw)==r["decoded_bytes"] and digest(raw)==r["decoded_sha256"]
            decoded=json.loads(raw)
            assert len(decoded["excluded"])==r["records"]
            r=decoded
        for row in r["excluded"]:
            j,t,out=replay(row,flags,classes,fixed,right,joint,args.outside_other)
            joined+=j;transfers+=t;exteriors+=out=="exterior";oversize+=out=="capacity"
            unique.setdefault(row["key"],row)
    normalized=b"".join(struct.pack("<I",k) for k in sorted(unique))
    print(json.dumps(dict(distinct=len(unique),sampled_proofs=exteriors+oversize,joins=joined,transfers=transfers,
                          oversized=oversize,exterior=exteriors,sorted_uint32_sha256=digest(normalized)),sort_keys=True))


if __name__=="__main__":
    main()

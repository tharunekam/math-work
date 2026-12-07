"""Extract bare unary and binary signed contradictions from coordinate proof trees."""
import argparse
import base64
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json
import struct
import zlib

N = 2187
F = 3481

def must(value, message):
    if not value:
        raise ValueError(message)

@lru_cache(maxsize=100000)
def add(a, b):
    c = 0
    for i in range(7):
        a, x = divmod(a, 3)
        b, y = divmod(b, 3)
        c += ((x + y) % 3) * 3**i
    return c

def rep(x):
    return min(x, add(x, x))

def sign(x, y, z):
    x, y, z = x % N, y % N, z % N
    t = add(add(x, y), z)
    d = add(x, add(y, y))
    return N * min(rep(d), rep(add(d,t)), rep(add(d,add(t,t)))) + t

def restore(repo, data):
    base = repo / "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323"
    flags = bytearray()
    for offset in (0,1150,2300,3450):
        v = json.loads((base / "short-domain" / f"bare-physical-flags-{offset}.json").read_bytes())
        b = zlib.decompress(base64.b64decode(v["flags_zlib_base64"], validate=True))
        must(sha256(b).hexdigest() == v["sha256"], "altered original flags")
        flags.extend(b)
    must(len(flags) == N * F and sha256(flags).hexdigest() == "ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0", "base flags")
    overlay = base / "nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json"
    for i in json.loads(overlay.read_bytes())["new_exterior_indices"]:
        must(flags[i] != 1, "incorrect unconditional exterior")
        flags[i] = 2
    must(sha256(flags).hexdigest() == "6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea", "original exterior union")
    k = (data / "classes.u32").read_bytes()
    must(sha256(k).hexdigest() == "00b88de0cbf2052a95c7a27a8dd6d6636ca6ba6aebcb23132cfa09f2e78a1981", "bare equality map")
    b = (data / "bare.txt").read_bytes()
    must(sha256(b).hexdigest() == "797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635", "original signed lines")
    G = set()
    for d,t in (map(int,row.split()) for row in b.splitlines()):
        G.add(N*min(rep(d),rep(add(d,t)),rep(add(d,add(t,t))))+t)
    return flags, k, G

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("checkout", type=Path)
    ap.add_argument("data", type=Path)
    ap.add_argument("output", type=Path)
    ap.add_argument("archives", type=Path, nargs="+")
    args = ap.parse_args()
    flags, groups, bare = restore(args.checkout, args.data)
    results = {}
    tested = 0
    nodes = 0
    def signed_step(step):
        x,y,z,w,p = step
        must(0 <= min(x,y,z,w) and max(x,y,z,w) < len(flags) and len({x,y,z}) == 3 and x//N == y//N == z//N and p in (1,2), "incorrect ternary join")
        must(groups[4*z:4*z+4] == groups[4*w:4*w+4], "invalid bare class transfer")
        return sign(x,y,z)
    def eval_node(doc):
        nonlocal nodes, tested
        nodes += 1
        term = doc.get("contradiction")
        joins = term["steps"] if term else doc["prerequisite_steps"]
        available = {}
        for t,step in enumerate(joins):
            x,y,z,w,p=step
            code=signed_step(step)
            if flags[w] == p or (w,p) in available:
                continue
            if (flags[x] != 1 and (x,1) not in available) or (flags[y] != p and (y,p) not in available):
                continue
            needed = ({code} if code not in bare else set())
            deps = {t}
            for v,a in ((x,1),(y,p)):
                if flags[v] != a:
                    ks,ss=available[v,a]
                    needed.update(ks); deps.update(ss)
            if len(needed) <= 2:
                available[w,p]=(needed,deps)
        def test(lits, extra, origin):
            nonlocal tested
            tested += 1
            needed=set();indices=set()
            for v,p in lits:
                if flags[v] == p:
                    continue
                if (v,p) not in available: return
                keys, proof=available[v,p];needed.update(keys);indices.update(proof)
            output=[joins[i] for i in sorted(indices)]
            if extra:
                v= signed_step(extra)
                if v not in bare: needed.add(v)
                output.append(extra)
                end=[[extra[2],1],[extra[2],2]]
            else:
                end=[list(x) for x in lits]
            if len(needed)>2:return
            must(needed,"a putative bare contradiction needs independent investigation")
            key=tuple(sorted(needed))
            if key not in results or len(output)<len(results[key]['steps']):
                results[key]={'keys':list(key),'terminal':end,'steps':output,'origin':origin}
        pref=doc.get("prefix") or [doc["root"]]
        if term:
            ls=[(v//2,1+v%2) for v in term['literals']]
            if term['terminal']=='opposite':
                must(len(ls)==2 and ls[0][0]==ls[1][0] and ls[0][1]!=ls[1][1], "invalid opposite")
            else:
                must(term['terminal']=='capacity' and len(set(ls))==len(ls)==28 and len({i//N for i,p in ls})==1 and all(p==1 for _,p in ls), "invalid capacity")
            test(ls, None, pref)
        else:
            for id,x,y,z in doc['physical']:
                test([(x,1),(y,1),(z,2)],[x,y,z,z,1],pref+[[doc['required'],id]])
    for f in args.archives:
        batch=json.loads(f.read_bytes())
        for r in batch["verified"]:
            raw=zlib.decompress(base64.b64decode(r["proof_zlib_base64"],validate=True))
            must(sha256(raw).hexdigest()==r["raw_sha256"],"invalid archive")
            tree=json.loads(raw)
            for doc in [tree["original_native_domain"],*tree["successor_certificates"]]:
                eval_node(doc)
    rr=sorted(results.values(),key=lambda r:(len(r['keys']),r['keys']))
    out={'scope':'Any one of the listed conjunctions is impossible on bare rooted specimen 323. The discovery native prefix does not enter the proof.','bare_flags_sha256':sha256(flags).hexdigest(),'bare_labels_sha256':sha256(groups).hexdigest(),'native_nodes':nodes,'terminals_tested':tested,'proofs':rr}
    args.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(json.dumps({'nodes':nodes,'tested':tested,'unary':[r['keys'][0] for r in rr if len(r['keys'])==1],'binary':sum(len(r['keys'])==2 for r in rr)}))
if __name__=='__main__':
    main()

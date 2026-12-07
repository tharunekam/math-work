"""Alternate exact signed Horn consequences under 7#1352 with compulsory native support projection."""
from pathlib import Path
import argparse,base64,collections,hashlib,itertools,json,struct,zlib
from importlib.machinery import SourceFileLoader
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(a):return zlib.decompress(base64.b64decode(a))
def enc(a):return base64.b64encode(zlib.compress(a,9)).decode()
def bit(a,i):return a[i//8]>>(i%8)&1
def put(a,i):a[i//8]|=1<<(i%8)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("geometry","rows","new_intersections","out"):p.add_argument(n,type=Path)
    a=p.parse_args();hs=a.geometry/"host-supply"
    geo=SourceFileLoader("g",str(a.geometry/"project-boundary.py")).load_module()
    prior=json.loads((hs/"global-native-final/projected.json").read_bytes());source=json.loads(a.new_intersections.read_bytes())
    assert source["prior_signed_sha256"]==prior["bitmask_sha256"]
    mask=bytearray(dec(source["bitmask_zlib_base64"]));assert sha(mask)==source["bitmask_sha256"]
    initial=bytes(mask);roster=bytearray(dec(prior["native_zlib_base64"]));assert sha(roster)==prior["native_sha256"]
    raw=a.rows.read_bytes();assert sha(raw)=="1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5"
    catalog={int(m):set(v["support"]) for m,v in json.loads((a.geometry/"all-native-meeting-lines.json").read_bytes())["native_marks"].items()}
    fixed=dict(tuple(map(int,l.split())) for l in (a.geometry/"known.tsv").read_text().splitlines())
    fixedkeys=geo.signed_families(fixed.items());assert len(fixed)==119
    positive=json.loads((hs/"exact/single-space-implications.json").read_bytes());edges=dec(positive["implication_pairs_LE32_zlib_base64"]);assert sha(edges)==positive["implication_pairs_LE32_sha256"]
    graph=collections.defaultdict(set)
    for k,v in struct.iter_unpack("<II",edges):graph[k].add(v)
    assert sum(map(len,graph.values()))==43449
    for key,values in source["additional_implications_for_unexcluded_shorts"].items():graph[int(key)].update(values)
    domain={};carriers=collections.defaultdict(lambda:collections.defaultdict(set));arms={}
    def coordinates(k):
        if k not in arms:
            d,t=divmod(k,N);arm={d,geo.rep[geo.add(d,t)],geo.rep[geo.add(d,geo.neg[t])]}
            assert k//N==min(arm) and len(arm)==(3 if t else 1)
            arms[k]=tuple((q,t) for q in sorted(arm))
        return arms[k]
    for m,i,*cs in struct.iter_unpack("<BH26H",raw):
        ix=8192*m+i
        if bit(roster,ix):
            ks=geo.signed_families(zip(cs[::2],cs[1::2]));domain[ix]=ks
            for k in ks:carriers[k][m].add(ix)
    def closure(roots):
        live=set(roots);todo=list(roots)
        while todo:
            k=todo.pop()
            for v in graph.get(k,()):
                if v not in live:live.add(v);todo.append(v)
        return frozenset(live)
    fixed_closure=closure(fixedkeys)
    fixed_axes={d:k for k in fixed_closure for d,t in coordinates(k)}
    base_shorts={d for k in fixed_closure for d,t in coordinates(k) if not t}
    def static(ks):
        dvals=dict(fixed_axes);shorts=set(base_shorts)
        for k in sorted(ks):
            for d,t in coordinates(k):
                if d in dvals and dvals[d]!=k:return ["incompatible",d,dvals[d],k]
                dvals[d]=k
                if not t:shorts.add(d)
        for u,v in itertools.combinations(sorted(shorts),2):
            for w in (geo.rep[geo.add(u,v)],geo.rep[geo.add(u,geo.neg[v])]):
                if w in shorts:return ["collinear_shorts",u,v,w]
        return None
    objects={};statics={};inverse=collections.defaultdict(set)
    for typ,spec in (("signed",{k:{k} for k in graph}),("native",domain)):
        for k,ks in spec.items():
            if typ=="signed" and bit(mask,k):continue
            full=tuple(sorted(closure(ks)-fixed_closure));i=(typ,k);objects[i]=full
            r=static(full)
            if r:statics[i]=r
            for v in full:inverse[v].add(i)
    assert not static(fixed_closure) and all(not bit(mask,k) for k in fixed_closure)
    masks=set();dead=set();todo=set(objects);stages=[]
    while todo:
        lost={};rows={}
        for obj in sorted(todo):
            typ,k=obj
            if typ=="signed" and bit(mask,k) or typ=="native" and k in dead:continue
            hits=sorted(v for v in objects[obj] if bit(mask,v))
            reason=["refuted",hits[0]] if hits else statics.get(obj)
            if reason:(lost if typ=="signed" else rows)[k]=reason
        if not lost and not rows:break
        dead.update(rows)
        projected={}
        for ix in rows:
            for k in domain[ix]:
                if not k%N or bit(mask,k) or k in lost or k in projected:continue
                ax={q for q,t in coordinates(k)}|{geo.rep[k%N]}
                for m,choices in carriers[k].items():
                    if ax & catalog[m] and choices<=dead:
                        projected[k]=[m,sorted(i%8192 for i in choices)];break
        todo=set()
        for k in set(lost)|set(projected):
            assert not bit(mask,k)
            for d,t in coordinates(k):put(mask,d*N+t)
            masks.add(k);todo.update(inverse.get(k,()))
        for ix in rows:roster[ix//8]&=~(1<<(ix%8))
        stages.append(dict(horn_signed=lost,removed_native=rows,compulsory_carrier=projected))
    assert all(not bit(mask,k) for k in fixed_closure)
    assert len(dead)==len(domain)-sum(b.bit_count() for b in roster)
    out=dict(condition="Native7#1352",previous_signed=source["bitmask_sha256"],previous_native=prior["native_sha256"],
        unrestricted_extra_shorts=source["newly_excluded_short_keys"],signed_host_horn_sha256=sha(edges),extra_signed_edges=source["additional_implications_for_unexcluded_shorts"],
        iterations=stages,extra_signed_families=sorted(masks),updated_cells=sum(b.bit_count() for b in mask),
        native_remaining=sum(b.bit_count() for b in roster),native19_remaining=[i%8192 for i in sorted(domain) if i//8192==19 and i not in dead],
        bitmask_sha256=sha(mask),bitmask_zlib_base64=enc(mask),native_sha256=sha(roster),native_zlib_base64=enc(roster))
    a.out.write_text(json.dumps(out,separators=(",",":"))+"\n")
    print([(len(j["horn_signed"]),len(j["removed_native"]),len(j["compulsory_carrier"])) for j in stages],out["updated_cells"],out["native_remaining"],len(out["native19_remaining"]),sha(mask))
if __name__=="__main__":main()

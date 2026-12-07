"""Propagate checked signed and native-domain obstructions under the physical donor 7#1352."""
import argparse
import base64
import collections
import hashlib
import itertools
import json
from pathlib import Path
import zlib

N=2187
def digest(raw):return hashlib.sha256(raw).hexdigest()
def read(path):return json.loads(path.read_bytes())
def decode(raw):return zlib.decompress(base64.b64decode(raw,validate=True))
def encode(raw):return base64.b64encode(zlib.compress(raw,9)).decode()
def active(bits,k):return bool(bits[k//8] & (1<<(k%8)))
def plus(a,b):return sum(p*((a//p+b//p)%3) for p in (1,3,9,27,81,243,729))
negative=[plus(i,i) for i in range(N)]
def direction(i):return min(i,negative[i])
def arms(d,t):return {direction(d),direction(plus(d,t)),direction(plus(d,negative[t]))}
def key(d,t):return min(arms(d,t))*N+t
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ('geometry','base','domain','traces','output'):parser.add_argument(name,type=Path)
    a=parser.parse_args();base=read(a.base);arc=read(a.domain/'cold-exclusions.json');export=read(a.domain/'manifest.json')
    mask=bytearray(decode(base['bitmask_zlib_base64']));rows=bytearray(decode(base['native_zlib_base64']))
    assert digest(mask)==arc['frozen_signed']==base['bitmask_sha256']==export['signed_sha256']
    assert digest(rows)==arc['frozen_native']==base['native_sha256']==export['native_sha256']
    for path,hashed in export['export_sha256'].items():assert digest((a.domain/path).read_bytes())==hashed
    fixed={int(x) for x in (a.domain/'fixed.tsv').read_bytes().splitlines()}
    closures={};supports=collections.defaultdict(lambda:collections.defaultdict(set));models={}
    for line in (a.domain/'horn.tsv').read_bytes().splitlines():
        k,n,*others=map(int,line.split());assert n==len(others);closures[~k]=fixed|{k,*others}
    for line in (a.domain/'rows.tsv').read_bytes().splitlines():
        m,i,*rest=map(int,line.split());ix=m*8192+i
        assert active(rows,ix) and len(rest)==27+rest[26]
        initial={key(x,y) for x,y in zip(rest[:26:2],rest[1:26:2])};assert len(initial)==7
        models[ix]=initial;closures[ix]=fixed|initial|set(rest[27:])
        for k in initial:supports[k][m].add(ix)
    assert len(models)==sum(v.bit_count() for v in rows)
    directions=read(a.geometry/'all-native-meeting-lines.json')['native_marks']
    native_lines={int(m):set(info['support']) for m,info in directions.items()}
    docs=read(a.traces)['conditional_signed_clauses'];clauses={tuple(r['literals']):j for j,r in enumerate(docs)}
    inverted=collections.defaultdict(list)
    for clause,j in clauses.items():inverted[clause[0]].append((set(clause),j))
    pending={k:['domain_exhaustion'] for k in arc['signed_keys']}
    for clause,j in clauses.items():
        if len(clause)==1 and not active(mask,clause[0]):pending.setdefault(clause[0],['physical_trace',j])
    fresh={};removed={};waves=[];before=base['updated_cells']
    while True:
        rs={};neg=pending;pending={}
        for obj,qs in closures.items():
            if obj<0 and (active(mask,~obj) or ~obj in neg):continue
            if obj>=0 and not active(rows,obj):continue
            already=next((x for x in sorted(qs) if active(mask,x)),None)
            if already is not None:why=['required_forbidden',already]
            else:
                j=next((j for x in sorted(qs) for literals,j in inverted[x] if literals<=qs),None)
                if j is None:continue
                why=['physical_trace',j]
            if obj<0:neg[~obj]=why
            else:rs[obj]=why
        if not rs and not neg:break
        for k in neg:
            assert k not in fixed and not active(mask,k)
            d,t=divmod(k,N);axes=arms(d,t);assert d==min(axes)
            for u in axes:
                v=u*N+t;assert not active(mask,v);mask[v//8]|=1<<(v%8)
        for ix in rs:assert active(rows,ix);rows[ix//8]&=~(1<<(ix%8))
        for k in {k for ix in rs for k in models[ix]}:
            if not k%N or active(mask,k):continue
            d,t=divmod(k,N);line=arms(d,t)|{direction(t)}
            for m,owners in supports[k].items():
                if line&native_lines[m] and not any(active(rows,i) for i in owners):
                    pending[k]=['native_support',m,sorted(i%8192 for i in owners)];break
        waves.append({'negatives':neg,'retired':rs});fresh.update(neg);removed.update(rs)
    assert not any(i//8192 in (7,19) for i in removed)
    out=dict(condition='Native 7#1352',source_signed=base['bitmask_sha256'],source_native=base['native_sha256'],source_domain_proof=digest((a.domain/'cold-exclusions.json').read_bytes()),source_physical=digest(a.traces.read_bytes()),waves=waves,extra_signed=sorted(fresh),retired_native_ids=sorted(removed),updated_cells=sum(v.bit_count() for v in mask),native_remaining=sum(v.bit_count() for v in rows),native19_remaining=base['native19_remaining'],bitmask_sha256=digest(mask),native_sha256=digest(rows),bitmask_zlib_base64=encode(mask),native_zlib_base64=encode(rows))
    a.output.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(len(fresh),len(removed),out['updated_cells']-before,out['updated_cells'],out['native_remaining'],[(len(w['negatives']),len(w['retired'])) for w in waves],out['bitmask_sha256'])
if __name__=='__main__':main()

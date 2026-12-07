"""Project independently proved physical table losses and signed implications at native 7#1352."""
import argparse
import base64
import collections
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path
import struct
import zlib
N=2187
P=(1,3,9,27,81,243,729)
def read(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def unpack64(x):return zlib.decompress(base64.b64decode(x))
def pack64(x):return base64.b64encode(zlib.compress(x,9)).decode()
def test(b,i):return b[i//8]>>(i%8)&1
def add(x,y):return sum(p*((x//p+y//p)%3) for p in P)
neg=[add(x,x) for x in range(N)];rep=[min(i,neg[i]) for i in range(N)]
@lru_cache(maxsize=None)
def arms(k):
    d,t=divmod(k,N);return tuple(sorted({rep[d],rep[add(d,t)],rep[add(d,neg[t])]}))
@lru_cache(maxsize=None)
def key(d,t):return N*min(arms(d*N+t))+t
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('geometry','bank','out'):p.add_argument(n,type=Path)
    p.add_argument('--marks',nargs='+',type=int,required=True);a=p.parse_args()
    h=a.geometry/'host-supply';w=h/'global-short'
    prev=read(w/'horn-projection.json');inputmask=unpack64(prev['bitmask_zlib_base64']);inputrows=unpack64(prev['native_zlib_base64'])
    assert sha(inputmask)==prev['bitmask_sha256'] and sha(inputrows)==prev['native_sha256']
    mask=bytearray(inputmask);table=bytearray(inputrows)
    fixed={key(*map(int,l.split())) for l in (a.geometry/'known.tsv').read_bytes().splitlines()}
    adj=collections.defaultdict(set);edge_sources={}
    for nm,v in [('old_unique',h/'exact/single-space-implications.json'),('new_unique',w/'host-supply/single-space-implications.json')]:
        j=read(v);raw=unpack64(j['implication_pairs_LE32_zlib_base64'])
        assert sha(raw)==j['implication_pairs_LE32_sha256'];edge_sources[nm]=sha(raw)
        for x,y in struct.iter_unpack('<II',raw):adj[x].add(y)
    for x,ys in prev['extra_signed_edges'].items():adj[int(x)].update(ys)
    for nm,f,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
        j=read(a.geometry/(nm+'.json'));raw=base64.b64decode(j[f]);assert sha(raw)==j['raw_sha256'];edge_sources[nm]=sha(raw)
        for r in struct.iter_unpack(fmt,raw):
            if nm=='wing-short':adj[r[0]].update(s*N for s in r[6:10])
            else:adj[r[0]].add(r[1])
    def closure(seed):
        todo=list(seed);ks=set(seed)
        while todo:
            for u in adj.get(todo.pop(),()):
                if u not in ks:ks.add(u);todo.append(u)
        return ks
    F=closure(fixed);assert not any(test(mask,k) for k in F)
    known={d:k for k in F for d in arms(k)};ss=sorted(d for d,k in known.items() if not k%N)
    @lru_cache(maxsize=None)
    def line_extras(a,b):
        return rep[add(a,b)],rep[add(a,neg[b])]
    def structural(values):
        axes=dict(known);short=set(ss)
        for k in sorted(values):
            for d in arms(k):
                if d in axes and axes[d]!=k:return ['conflicting_sums',d,axes[d],k]
                axes[d]=k
                if k%N==0:short.add(d)
        for x,y in itertools.combinations(sorted(short),2):
            for z in line_extras(x,y):
                if z in short:return ['collinear_shorts',x,y,z]
    assert not structural(F)
    raw=a.bank.read_bytes();assert sha(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    native={};carriers=collections.defaultdict(lambda:collections.defaultdict(set))
    for m,i,*rc in struct.iter_unpack('<BH26H',raw):
        ix=8192*m+i
        if test(table,ix):
            ks={key(d,t) for d,t in zip(rc[::2],rc[1::2])};assert len(ks)==7;native[ix]=ks
            for k in ks:carriers[k][m].add(ix)
    pos={**{~k:{k} for k in adj if not test(mask,k)},**native}
    full={o:closure(v)-F for o,v in pos.items()};incomp={o:c for o,v in full.items() if (c:=structural(v))}
    inv=collections.defaultdict(set)
    for obj,ks in full.items():
        for k in ks:inv[k].add(obj)
    sources={};initial_native={};seeds={}
    physics=read(w/'clause-horn-independent.json')
    assert physics['prior_mask_sha256']==sha(inputmask)
    for r in physics['conditional_results']:
        if r['kind']=='signed':seeds[r['root']]=['original_clause',r['ordinal']]
        else:initial_native[r['root']]=['original_clause',r['ordinal']]
    packet=read(w/'short-companions/projection-independent.json')
    assert packet['scalar_count']==17 and packet['individually_refuted_models']==36
    for label,why in packet['all_signed_physical_witnesses'].items():
        ix=int(label[1:])
        if label[0]=='s':seeds.setdefault(ix,['short_companion',why['cause']])
        else:initial_native.setdefault(ix,['short_companion',why['cause']])
    for m in a.marks:
        assert m not in (7,19);fn=h/'global-native-all'/f'mark-{m:02}.json';doc=read(fn);sources[m]=sha(fn.read_bytes())
        for ix in map(int,doc['verified_obstructions']):
            assert ix//8192==m
            if ix in native:initial_native.setdefault(ix,['physical_native',m])
    comp={int(m):set(r['support']) for m,r in read(a.geometry/'all-native-meeting-lines.json')['native_marks'].items()}
    current=set(pos);stages=[];dead=set();all_lost=set()
    while current or seeds or initial_native:
        lost,rows=seeds,initial_native;seeds={};initial_native={}
        for obj in sorted(current):
            if obj>=0 and obj in dead:continue
            if obj<0 and test(mask,~obj):continue
            b=next((k for k in sorted(full[obj]) if test(mask,k)),None)
            why=['forbidden_consequence',b] if b is not None else incomp.get(obj)
            if why is not None:
                if obj<0:lost.setdefault(~obj,why)
                else:rows.setdefault(obj,why)
        if not lost and not rows:break
        dead.update(rows);more={}
        for ix in rows:
            for k in native[ix]:
                if not k%N or k in lost or k in more or test(mask,k):continue
                pg=set(arms(k))|{rep[k%N]}
                for m,ids in sorted(carriers[k].items()):
                    if pg.intersection(comp[m]) and ids<=dead:
                        more[k]=[m,sorted(i%8192 for i in ids)];break
        current=set()
        for k in set(lost)|set(more):
            assert k not in F and not test(mask,k) and min(arms(k))==k//N
            all_lost.add(k)
            for d in arms(k):
                i=d*N+k%N;assert not test(mask,i);mask[i//8]|=1<<(i%8)
            current.update(inv.get(k,()))
        for i in rows:assert test(table,i);table[i//8]&=~(1<<(i%8))
        stages.append(dict(negatives=lost,retired=rows,unsupported_longs=more))
    assert all(test(table,i) for i in native if i//8192==19)
    n=sum(b.bit_count() for b in table);c=sum(b.bit_count() for b in mask)
    out=dict(condition='Native 7#1352',input_signed=sha(inputmask),input_native=sha(inputrows),input_marks=sources,edge_rosters=edge_sources,stage_proofs=stages,extra_signed=sorted(all_lost),updated_cells=c,native_remaining=n,native19_remaining=sorted(ix%8192 for ix in native if ix//8192==19 and test(table,ix)),bitmask_sha256=sha(mask),native_sha256=sha(table),bitmask_zlib_base64=pack64(mask),native_zlib_base64=pack64(table))
    a.out.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print(c,n,len(all_lost),[(len(j['negatives']),len(j['retired']),len(j['unsupported_longs'])) for j in stages],sha(mask))
if __name__=='__main__':main()

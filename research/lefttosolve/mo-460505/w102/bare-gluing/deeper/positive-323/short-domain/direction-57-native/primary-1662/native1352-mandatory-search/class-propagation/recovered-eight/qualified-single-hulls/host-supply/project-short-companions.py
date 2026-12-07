"""Intersect actual signed closures with verified conditional short/companion exclusions."""
import argparse,base64,bisect,collections,hashlib,itertools,json,struct,zlib
from pathlib import Path
N=2187
def read(p):return json.loads(p.read_bytes())
def sha(b):return hashlib.sha256(b).hexdigest()
def dec(s):return zlib.decompress(base64.b64decode(s))
def uleb(data):
    n=shift=0
    for b in data:
        n|=(b%128)<<shift
        if b<128:yield n;n=shift=0
        else:shift+=7
    assert shift==0
def plus(x,y):return sum(p*((x//p+y//p)%3) for p in (1,3,9,27,81,243,729))
neg=[plus(x,x) for x in range(N)];rep=[min(x,neg[x]) for x in range(N)]
def key(a,t):return N*min(rep[a],rep[plus(a,t)],rep[plus(a,neg[t])])+t
def has(mask,i):return mask[i//8]>>(i%8)&1
def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('geometry','rows','out'):p.add_argument(name,type=Path)
    a=p.parse_args();h=a.geometry/'host-supply';w=h/'global-short';comp=w/'short-companions';spec=read(comp/'complete.json');assert spec['fixed_signed_contradictions']==0;frozen=read(w/'native-first12.json')
    mask=dec(frozen['bitmask_zlib_base64']);models=dec(frozen['native_zlib_base64']);assert sha(mask)==spec['frozen_signed']
    graph=collections.defaultdict(set)
    for path in [h/'exact/single-space-implications.json',w/'host-supply/single-space-implications.json']:
        d=read(path);b=dec(d['implication_pairs_LE32_zlib_base64']);assert sha(b)==d['implication_pairs_LE32_sha256']
        for x,y in struct.iter_unpack('<II',b):graph[x].add(y)
    for x,ys in read(w/'horn-projection.json')['extra_signed_edges'].items():graph[int(x)].update(ys)
    for n,ff,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
        j=read(a.geometry/(n+'.json'));raw=base64.b64decode(j[ff]);assert sha(raw)==j['raw_sha256']
        for r in struct.iter_unpack(fmt,raw):
            if n=='wing-long':graph[r[0]].add(r[1])
            else:graph[r[0]].update(x*N for x in r[6:10])
    def closure(roots):
        paths={k:None for k in roots};Q=list(paths)
        while Q:
            k=Q.pop()
            for z in graph.get(k,()):
                if z not in paths:Q.append(z);paths[z]=k
        return paths
    fixed=closure({key(*map(int,l.split())) for l in (a.geometry/'known.tsv').read_bytes().splitlines()})
    shorts={r[0] for r in spec['root_counts']};assert not shorts.intersection(fixed)
    native={};raw=a.rows.read_bytes();assert sha(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    for m,j,*v in struct.iter_unpack('<BH26H',raw):
        ix=8192*m+j
        if has(models,ix):native[ix]={key(d,t) for d,t in zip(v[::2],v[1::2])}
    targets=collections.defaultdict(list); active={}
    inputs={**{~k:{k} for k in (graph.keys()|shorts) if not has(mask,k)},**native}
    for obj,roots in inputs.items():
        live=closure(roots);local=sorted(set(live)&shorts)
        if local:
            active[obj]=tuple(sorted(live.keys()-fixed.keys()))
            for s in local:targets[s].append(obj)
    out={}; count=0;cold=hashlib.sha256()
    totals={r[0]:r[1] for r in spec['root_counts']};positive_sites=read(w/'all-positive-23839.json')
    newpos={int(k):v for k,v in json.loads(dec(positive_sites['positive_sites_zlib_base64'])).items()}
    phys=(a.geometry/'physical-1352-saturated.u8').read_bytes();assert sha(phys)==spec['physical_flags'];orig={}
    def signed_path(roots,t):
        pp=closure(roots|fixed.keys());q=t;ls=[t]
        while pp[q] is not None:q=pp[q];ls.append(q)
        return ls[::-1]
    for filename,expected in spec['witness_shards']:
        source=comp/filename;assert sha(source.read_bytes())==expected;j=read(source);raw=dec(j['payload_zlib_base64']);assert sha(raw)==j['uncompressed_sha256'];it=iter(uleb(raw))
        for s in it:
            n=next(it);assert totals.pop(s)==n;ks=[];back=[];k=0
            for z in range(n):k+=next(it);ks.append(k);back.append(next(it))
            cold.update(struct.pack('<II',s,n));cold.update(struct.pack('<'+'I'*n,*ks))
            count+=n;aug=newpos[s];augset=set(aug);posmarks={}
            for obj in targets[s]:
                literals=active[obj]
                if obj in out:continue
                for x in literals:
                    idx=bisect.bisect_left(ks,x)
                    if idx==n or ks[idx]!=x:continue
                    ix,iy=divmod(back[idx],27);v=aug[ix];m,xx=divmod(v,N)
                    if m not in orig:orig[m]=[i for i in range(N) if phys[N*m+i]==1]
                    if m not in posmarks:posmarks[m]=sorted(set(orig[m])|{pt%N for pt in aug if pt//N==m})
                    yy=posmarks[m][iy];total=x%N;zz=plus(total,neg[plus(xx,yy)])
                    assert xx!=yy and phys[N*m+zz]==2 and (N*m+yy in augset or phys[N*m+yy]==1)
                    assert key(rep[plus(xx,neg[yy])],total)==x
                    root=inputs[obj];out[obj]=dict(cause=[s,x],paths=[signed_path(root,k) for k in (s,x)],mark=m,points=[xx,yy,zz]);break
    assert not totals and cold.hexdigest()==spec['canonical_root_count_key_u32_sha256']
    signed={~i:r for i,r in out.items() if i<0};removed={i:r for i,r in out.items() if i>=0};output=dict(scope='Native7#1352',baseline_signed_sha256=sha(mask),baseline_native_sha256=sha(models),all_verified_conditional_companions=count,antecedent_count=len(inputs)-len(native),native_rows=len(native),signed_roots_ruled_out=signed,native_rows_ruled_out=removed,held_native19_matching=[i%8192 for i in removed if i//8192==19])
    a.out.write_text(json.dumps(output,separators=(',',':'))+'\n')
    print(count,len(inputs),len(signed),len(removed),output['held_native19_matching'])
if __name__=='__main__':main()

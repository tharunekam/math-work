"""Project original signed clauses through exact native implications at the fixed donor, with no extra host assignment."""
import argparse,base64,collections,hashlib,itertools,json,struct,zlib
from pathlib import Path
from importlib.machinery import SourceFileLoader
N=2187
def sha(b):return hashlib.sha256(b).hexdigest()
def inflate(v):return zlib.decompress(base64.b64decode(v))
def mask(d,i):return d[i//8]>>(i%8)&1
def leb(field):
    n=s=0
    for x in base64.b64decode(field):
        n|=(x&127)<<s
        if x<128:yield n;n=s=0
        else:s+=7
    assert s==0
def clauses(name,doc):
    if name=='old':
        it=iter(leb(doc['packed_base64']));n=next(it);alpha=list(itertools.accumulate(next(it) for _ in range(n)));old=[]
        for length in it:
            c=next(it);p=old[:length];s=p[-1] if p else 0
            for _ in range(c):s+=next(it);p.append(s)
            old=p;yield [alpha[i] for i in p]
    elif name=='triangles':
        it=iter(leb(doc['packed_base64']));n=next(it)
        for _ in range(n):
            ls=[next(it) for i in range(next(it))];next(it)
            for i in range(2*next(it)):next(it)
            next(it);next(it)
            for j in range(2):
                for i in range(next(it)):next(it)
            for i in range(5*next(it)):next(it)
            yield ls
        assert next(it,None) is None
    elif name=='p0':
        it=iter(leb(doc['packed_base64']));a=0
        for da in it:
            a+=da;b=0
            for i in range(next(it)):b+=next(it);yield [a,b]
    elif name in ('p1','p2'):
        it=iter(leb(doc['leb128_base64']));a=b=0
        for da in it:
            a+=da;b=(0 if da else b)+next(it);yield [a,b]
    elif name=='p3':
        for r in doc['records']:yield r[:2]
    elif name.startswith('53fd'):
        for r in doc['proofs']:yield r['signed']
    elif name.startswith('4fc1'):
        yield from doc['signed']
    else:
        b=inflate(doc['proof_zlib_base64']);assert sha(b)==doc['proof_sha256']
        for r in json.loads(b):yield r['keys']
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("geometry",type=Path);p.add_argument("rows",type=Path);p.add_argument("out",type=Path);a=p.parse_args()
    base=a.geometry;hs=base/'host-supply';st=hs/'global-short';g=SourceFileLoader('g',str(base/'project-boundary.py')).load_module()
    prior=json.loads((st/'horn-projection.json').read_bytes());bits=inflate(prior['bitmask_zlib_base64']);native=inflate(prior['native_zlib_base64'])
    assert sha(bits)=='fec57ae784aaf3486708e5b96762ad8f261641cd78c0661c8ad1b94a2d6ed8a9'
    adj=collections.defaultdict(set);inputs={};dig=lambda path:sha(path.read_bytes())
    for i,v in enumerate([hs/'exact/single-space-implications.json',st/'host-supply/single-space-implications.json']):
        j=json.loads(v.read_bytes());b=inflate(j['implication_pairs_LE32_zlib_base64']);assert sha(b)==j['implication_pairs_LE32_sha256']
        inputs['host'+str(i)]=dig(v)
        for x,y in struct.iter_unpack('<II',b):adj[x].add(y)
    for u,vs in prior['extra_signed_edges'].items():adj[int(u)].update(vs)
    for name,field,fmt in [('wing-short','raw_records_base64','<IB9H'),('wing-long','records_base64','<IIB4HB')]:
        f=base/(name+'.json');j=json.loads(f.read_bytes());b=base64.b64decode(j[field]);assert sha(b)==j['raw_sha256'];inputs[name]=dig(f)
        for r in struct.iter_unpack(fmt,b):
            if name=='wing-long':adj[r[0]].add(r[1])
            else:adj[r[0]].update(x*N for x in r[6:10])
    fixed=g.signed_families(tuple(map(int,l.split())) for l in (base/'known.tsv').read_bytes().splitlines())
    def close(start):
        seen=set(start);todo=list(start)
        while todo:
            for v in adj.get(todo.pop(),()):
                if v not in seen:seen.add(v);todo.append(v)
        return seen
    F=close(fixed);assert not any(mask(bits,k) for k in F)
    rows={};raw=a.rows.read_bytes();assert sha(raw)=='1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5'
    for m,i,*ds in struct.iter_unpack('<BH26H',raw):
        ix=8192*m+i
        if mask(native,ix):rows[ix]=g.signed_families(zip(ds[::2],ds[1::2]))
    assert len(rows)==16156
    child={};inv=collections.defaultdict(set);rem={}
    for obj,start in itertools.chain(((~k,{k}) for k in adj if not mask(bits,k)),rows.items()):
        extra=close(start)-F;bad=[k for k in extra if mask(bits,k)]
        if bad:rem[obj]=['prior',min(bad)];continue
        for v in extra:inv[v].add(obj)
        child[obj]=extra
    refs=json.loads((base/'input-clause-files.json').read_bytes());counts={}
    allroot=None
    for name in ['old','triangles','p0','p1','p2','p3','53fde84a64f9a1af057a08742e2c6b34f0371fd9','4fc174230852dc9c4e5caef9600d30b2650b5977','2424','5035','8621']:
        filename=base/('clause-'+name+'.cache');b=filename.read_bytes();inputs[name]=sha(b)
        if name in refs and isinstance(refs[name],dict):assert sha(b)==refs[name]['sha256']
        n=0
        for line in clauses(name,json.loads(b)):
            common=set(line);assert len(line)==len(common);ls=common-F;ref=[name,n,line];n+=1
            if any(mask(bits,v) for v in ls):continue
            if not ls:allroot=ref;break
            if len(ls)==1:
                v,=ls;rem.setdefault(~v,ref)
            slots=[inv.get(v) for v in ls]
            if all(slots):
                slots.sort(key=len)
                for obj in slots[0]:
                    if obj not in rem and all(obj in c for c in slots[1:]):rem[obj]=ref
        counts[name]=n
        if allroot:break
    out=dict(condition='D393=1865, native 7#1352',frozen_negative=sha(bits),frozen_native=sha(native),
        raw_ternary_signed_inputs=inputs,graph_edges=sum(map(len,adj.values())),graph_antecedents=len(adj),
        base_signed_closure=sorted(F),source_counts=counts,whole_branch=allroot,
        signed_exclusions={~x:y for x,y in rem.items() if x<0},native_exclusions={x:y for x,y in rem.items() if x>=0})
    a.out.write_text(json.dumps(out,separators=(',',':'))+'\n');print(len(F),out['graph_edges'],sum(counts.values()),allroot,len(out['signed_exclusions']),len(out['native_exclusions']))
if __name__=='__main__':main()

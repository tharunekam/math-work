"""Scan an exact source-index range of the 313461 extendible size-404 parents."""
import argparse, collections, ctypes, gzip, hashlib, itertools, json, lzma, os, subprocess, sys
from pathlib import Path
REPOSITORY = "https://github.com/tharunekam/math-work.git"
OIDS = {"bundle.json":"dd2f3dd6f27cad575f148129a1ee7f11dbb04fff","source.gz":"b504d325515997f23f0e968ac24de0df68562e79","enum.c":"cc979e12b12f9dd76be134eae146583ed6ceb634","decode.cpp":"e7025fc31cc31cffbd11883acfb58a965e3d4813","canon.cpp":"29e86fa070ecb7f6b8550f919d3847d85954cb66"}
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(args,**kwargs):return subprocess.run(args,check=True,**kwargs)
def main():
 pa=argparse.ArgumentParser();pa.add_argument('--first',type=int,required=True);pa.add_argument('--stop',type=int,required=True);pa.add_argument('--limit',type=int,default=25000000);pa.add_argument('--work',type=Path,required=True);pa.add_argument('--git',type=Path);a=pa.parse_args()
 assert 0<=a.first<a.stop<=313461 and a.limit>0
 a.work.mkdir(exist_ok=True,parents=True);work=a.work.resolve();repo=(a.git or work/'objects.git').resolve()
 if not repo.exists():run(['git','init','-q','--bare',str(repo)])
 def materialize(data):
  missing=[h for h in data.values() if subprocess.run(['git','-C',str(repo),'cat-file','-e',h],stderr=subprocess.DEVNULL).returncode]
  if missing:run(['git','-C',str(repo),'fetch','-q','--no-tags','--depth=1',REPOSITORY,*missing])
  for name,h in data.items():(work/name).write_bytes(subprocess.check_output(['git','-C',str(repo),'cat-file','blob',h]))
 materialize(OIDS);meta=json.loads((work/'bundle.json').read_bytes())['storage']['catalogues']['17'];assert meta['number_of_isomorphism_classes']==313461
 parts=[p for p in meta['parts'] if max(a.first,p['first'])<min(a.stop,p['past_last'])]
 materialize({f"handles-{p['first']}.gz":p['gzip_blob'] for p in parts})
 run(['c++','-std=c++17','-O3','-fPIC','-shared','decode.cpp','canon.cpp','-o','helpers.so'],cwd=work);run(['cc','-std=c11','-O3','enum.c','-o','enumerate'],cwd=work)
 lib=ctypes.CDLL(str(work/'helpers.so'));lib.rebuild_deleted.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_uint,ctypes.c_char_p,ctypes.c_void_p];lib.canonical_triples.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_void_p,ctypes.c_void_p]
 orig=gzip.decompress((work/'source.gz').read_bytes());assert sha(orig)=='67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9' and len(orig)==2028*85
 num=0;inputs={};prior=-1;out=ctypes.create_string_buffer(85)
 for p in parts:
  compressed=(work/f"handles-{p['first']}.gz").read_bytes();raw=gzip.decompress(compressed);assert sha(compressed)==p['gzip_sha256'] and sha(raw)==p['raw_sha256'] and len(raw)==(p['past_last']-p['first'])*16
  for i in range(max(a.first,p['first']),min(a.stop,p['past_last'])):
   at=16*(i-p['first']);r=raw[at:at+16];z=int.from_bytes(r[4:15],'little');pi=bytes((z>>(j*5))&31 for j in range(17));oid=int.from_bytes(r[:2],'little');edge=int.from_bytes(r[2:4],'little');assert 0<=oid<2028
   assert lib.rebuild_deleted(17,orig[oid*85:oid*85+85],edge,pi,out)==404;m=int.from_bytes(out.raw,'little');assert m>prior;prior=m;inputs[i]=m
 assert list(inputs)==list(range(a.first,a.stop));inputbytes=b''.join(m.to_bytes(85,'little') for m in inputs.values())
 with (work/'input.txt').open('w') as f:
  for i,m in inputs.items():print(i,format(m,'0680b')[::-1],file=f)
 with (work/'rows.jsonl').open('w') as log:run(['./enumerate','input.txt',str(a.limit),'links.bin','17','404','484','80','335'],stdout=log,cwd=work)
 rows=[json.loads(l) for l in (work/'rows.jsonl').read_text().splitlines()];assert [z['row'] for z in rows]==list(inputs)
 raw=(work/'links.bin').read_bytes();assert len(raw)%21==0
 T17=list(itertools.combinations(range(17),3));P17=list(itertools.combinations(range(17),2));T18=list(itertools.combinations(range(18),3));IDX={t:i for i,t in enumerate(T18)}
 witness=[];counts=collections.Counter();seen=set();canon=ctypes.create_string_buffer(102);per=ctypes.create_string_buffer(18)
 for off in range(0,len(raw),21):
  r=raw[off:off+21];assert r not in seen;seen.add(r);parent=int.from_bytes(r[:4],'little');link=int.from_bytes(r[4:],'little');assert parent in inputs and link.bit_count()==80
  E={t for j,t in enumerate(T17) if inputs[parent]>>j&1}|{(x,y,17) for j,(x,y) in enumerate(P17) if link>>j&1};assert len(E)==484 and all(sum(v in t for t in E)>=80 for v in range(18))
  missing=set(T18)-E
  for a0,b,c,d in itertools.combinations(range(18),4):
   faces={(a0,b,c),(a0,b,d),(a0,c,d),(b,c,d)};absent=faces-E;assert absent
   if len(absent)==1:missing-=absent
  assert not missing
  h=sum(1<<IDX[t] for t in E).to_bytes(102,'little');assert lib.canonical_triples(18,h,canon,per)==0
  pp=bytes(per.raw);assert sorted(pp)==list(range(18));rel=sum(1<<IDX[tuple(sorted(pp[v] for v in t))] for t in E).to_bytes(102,'little');assert rel==canon.raw
  counts[parent]+=1;witness.append({'parent':parent,'link_le':r[4:].hex(),'canonical_le':rel.hex(),'pi':pp.hex()})
 assert all(counts[z['row']]==z['positives'] for z in rows)
 def save(name,data): (work/(name+'.xz')).write_bytes(lzma.compress(data,preset=5))
 save('rows.jsonl',(work/'rows.jsonl').read_bytes());save('verified.jsonl',b''.join((json.dumps(x,separators=(',',':'))+'\n').encode() for x in witness))
 holes=[z['row'] for z in rows if not z['complete']];receipt={'schema':'w67-extendible404-to-saturated484-shard-v1','first':a.first,'stop':a.stop,'node_limit_per_parent':a.limit,'input_sha256':sha(inputbytes),'object_pins':OIDS,'source_catalogue_sha256':meta['raw_sorted_child_sha256'],'source_label':'Each of 313461 input classes has 404 triples on 17 points and at least one addable triple.','target_scope':'All saturated tetrahedron-free 18-vertex extensions with 484 edges, added degree 80, retained total degrees >=80. Families with a 405 deletion fall outside this scope.','dependencies':'finite tetrahedron-free upper bounds through order 17 (1,3,7,14,23,36,54,75,102,136,174,220,275,335,405), as used by the induced-cut solver; historical complete 2028 size405 catalogue.','completed':len(rows)-len(holes),'unresolved':holes,'labelled_positive':len(witness),'distinct_local_classes':len({z['canonical_le'] for z in witness}),'nodes':sum(z['nodes'] for z in rows),'rows_xz_sha256':sha((work/'rows.jsonl.xz').read_bytes()),'verified_xz_sha256':sha((work/'verified.jsonl.xz').read_bytes())}
 (work/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:receipt[k] for k in ('first','stop','completed','unresolved','labelled_positive','distinct_local_classes','nodes')}));return bool(holes)
if __name__=='__main__':sys.exit(main())

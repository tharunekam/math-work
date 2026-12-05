"""Scan an exact source-index range of the 35541 saturated size-404 parents."""
import argparse, collections, ctypes, gzip, hashlib, itertools, json, lzma, os, subprocess, sys
from pathlib import Path
REPOSITORY = "https://github.com/tharunekam/math-work.git"
OIDS = {"saturated404.bin.xz":"1a2883379e31c042d581824da3d149b2d87be984","enum.c":"cc979e12b12f9dd76be134eae146583ed6ceb634","canon.cpp":"29e86fa070ecb7f6b8550f919d3847d85954cb66"}
sha=lambda b:hashlib.sha256(b).hexdigest()
def run(args,**kwargs):return subprocess.run(args,check=True,**kwargs)
def main():
 pa=argparse.ArgumentParser();pa.add_argument('--first',type=int,required=True);pa.add_argument('--stop',type=int,required=True);pa.add_argument('--limit',type=int,default=25000000);pa.add_argument('--work',type=Path,required=True);pa.add_argument('--git',type=Path);a=pa.parse_args()
 assert 0<=a.first<a.stop<=35541 and a.limit>0
 a.work.mkdir(exist_ok=True,parents=True);work=a.work.resolve();repo=(a.git or work/'objects.git').resolve()
 if not repo.exists():run(['git','init','-q','--bare',str(repo)])
 def materialize(data):
  missing=[h for h in data.values() if subprocess.run(['git','-C',str(repo),'cat-file','-e',h],stderr=subprocess.DEVNULL).returncode]
  if missing:run(['git','-C',str(repo),'fetch','-q','--no-tags','--depth=1',REPOSITORY,*missing])
  for name,h in data.items():(work/name).write_bytes(subprocess.check_output(['git','-C',str(repo),'cat-file','blob',h]))
 materialize(OIDS)
 run(['c++','-std=c++17','-O3','-fPIC','-shared','canon.cpp','-o','helpers.so'],cwd=work);run(['cc','-std=c11','-O3','enum.c','-o','enumerate'],cwd=work)
 lib=ctypes.CDLL(str(work/'helpers.so'));lib.canonical_triples.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_void_p,ctypes.c_void_p]
 compressed=(work/'saturated404.bin.xz').read_bytes();assert sha(compressed)=='82724f9811544eb6753b8fe576338f18db8ba839517af04b9339d42477abee8b'
 roster=lzma.decompress(compressed);assert len(roster)==35541*85 and sha(roster)=='95b040dfc6d7313d1b955062cf702a3d291b6493c39b628401bc88eee22f3532'
 inputs={i:int.from_bytes(roster[i*85:i*85+85],'little') for i in range(a.first,a.stop)};assert all(m.bit_count()==404 for m in inputs.values())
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
 holes=[z['row'] for z in rows if not z['complete']];receipt={'schema':'w67-saturated335desc404-to-saturated484-shard-v1','first':a.first,'stop':a.stop,'node_limit_per_parent':a.limit,'input_sha256':sha(inputbytes),'object_pins':OIDS,'source_catalogue_sha256':sha(roster),'source_label':'Each of 35541 input classes is saturated on 17 points with 404 edges and has a 335-edge 16-vertex deletion.','target_scope':'All saturated tetrahedron-free 18-vertex extensions with 484 edges, added degree 80, retained total degrees >=80. Families with a 405 deletion fall outside this scope.','dependencies':'finite tetrahedron-free upper bounds through order 17 (1,3,7,14,23,36,54,75,102,136,174,220,275,335,405), as used by the induced-cut solver; complete 35541 selected saturated size404 roster with independently verified relabelings.','completed':len(rows)-len(holes),'unresolved':holes,'labelled_positive':len(witness),'distinct_local_classes':len({z['canonical_le'] for z in witness}),'nodes':sum(z['nodes'] for z in rows),'rows_xz_sha256':sha((work/'rows.jsonl.xz').read_bytes()),'verified_xz_sha256':sha((work/'verified.jsonl.xz').read_bytes())}
 (work/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps({k:receipt[k] for k in ('first','stop','completed','unresolved','labelled_positive','distinct_local_classes','nodes')}));return bool(holes)
if __name__=='__main__':sys.exit(main())

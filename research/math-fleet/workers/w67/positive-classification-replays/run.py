"""Reproduce two finite extension computations on explicit disjoint source ranges."""
import argparse,collections,gzip,hashlib,json,lzma,subprocess
from pathlib import Path
URL='https://github.com/tharunekam/math-work.git'
OBJECTS={'unique335':{'input.gz':'0f77fd00f2ea3016a58c6b03f70e7f0fc2aa1abe','search.c':'ee7dc532d9ea34e7189dd261d486213bf797826f','check.c':'c5d59ed45ccfaa3b336bee5e7dde1e9dcd550b1b','canon.cpp':'29e86fa070ecb7f6b8550f919d3847d85954cb66'},'independent405':{'input.bin':'c7f0e26805cb02965b3aa1d42bb7b6db43b76dc4','raw-solver.cpp':'7e0052a84f8f4c19dcc362977e771e9ed6014025','primary.links.xz':'26d239c9dfe13379de25499fc956cd2db7c7a1c9','primary.rows.xz':'a25fea3c92e6fdfeee0a0b2486f4a5fb8289bf71'}}
def run(*args,cwd=None,stdout=None):subprocess.run(args,cwd=cwd,stdout=stdout,check=True)
def sha(b):return hashlib.sha256(b).hexdigest()
def materialize(path,sources):
 git=path/'objects.git';run('git','init','-q','--bare',str(git));run('git','-C',str(git),'fetch','-q','--depth=1','--no-tags',URL,*sources.values())
 for f,o in sources.items():(path/f).write_bytes(subprocess.check_output(['git','-C',str(git),'cat-file','blob',o]))
def compress(path,names):
 files={}
 for name in names:
  b=(path/name).read_bytes();z=lzma.compress(b,preset=5);(path/(name+'.xz')).write_bytes(z);files[name+'.xz']={'bytes':len(z),'raw_sha256':sha(b),'compressed_sha256':sha(z)}
 return files
def unique335(w,first,stop):
 raw=gzip.decompress((w/'input.gz').read_bytes());assert len(raw)==958*70;(w/'input.bin').write_bytes(raw)
 with (w/'selected.txt').open('w') as f:
  for i in range(first,stop):
   b=int.from_bytes(raw[i*70:(i+1)*70],'little');assert b.bit_count()==335;print(i,format(b,'0560b')[::-1],file=f)
 run('cc','-O3','-std=c11','search.c','-o','solver',cwd=w);run('cc','-O2','-std=c11','-c','check.c','-o','check.o',cwd=w);run('c++','-O3','-std=c++17','-c','canon.cpp','-o','canon.o',cwd=w);run('c++','check.o','canon.o','-o','classify',cwd=w)
 with (w/'rows.jsonl').open('w') as f:run('./solver','selected.txt','150000000','labels','16','335','404','70','275',cwd=w,stdout=f)
 rows=[json.loads(x) for x in (w/'rows.jsonl').read_text().splitlines()];assert [x['row'] for x in rows]==list(range(first,stop))
 labels=(w/'labels').read_bytes();assert len(labels)==17*sum(x['positives'] for x in rows)
 counts=collections.Counter();last=-1;seen=set()
 for j in range(0,len(labels),17):
  b=labels[j:j+17];i=int.from_bytes(b[:2],'little');assert first<=i<stop and i>=last
  if i!=last:seen.clear();last=i
  assert b not in seen;seen.add(b);counts[i]+=1
 assert all(counts[x['row']]==x['positives'] for x in rows)
 with (w/'class-counts.json').open('w') as f:run('./classify','16','335','404','70','958','2','input.bin','labels','out',cwd=w,stdout=f)
 q=json.loads((w/'class-counts.json').read_bytes());assert q['labels']==sum(counts.values()) and q['classes']==q['saturated']+q['extendible']
 return {'schema':'w67-unique335-positive-table-v1','input_raw_sha256':sha(raw),'nodes':sum(x['nodes'] for x in rows),'node_limit_per_row':150000000,'unresolved':[x['row'] for x in rows if not x['complete']],'labelled':q['labels'],'local_classes':q['classes'],'local_saturated':q['saturated'],'local_extendible':q['extendible'],'files':compress(w,['rows.jsonl','labels','out.classes','out.maps','out.origins','out.saturated','out.extendible'])}
def independent405(w,first,stop):
 raw=(w/'input.bin').read_bytes();assert len(raw)==2028*85 and sha(raw)=='67867f8a630f9c6a278625963dd8bcbb41257f0773d4006e5331fa406c677ed9'
 # These localized changes select source IDs and a higher per-row limit. Every
 # edge constraint, expansion order, output record and test is inherited intact.
 s=(w/'raw-solver.cpp').read_text()
 reps=[('#include <stdexcept>','#include <stdexcept>\n#include <set>\nunsigned long long nodeLimit;'),('++nodes>25000000','++nodes>nodeLimit'),('if(argc!=3)return 2;', 'if(argc!=5)return 2;nodeLimit=std::stoull(argv[4]);std::ifstream sel(argv[3]);std::set<int> selected;int selrow; while(sel>>selrow)selected.insert(selrow);if(selected.empty())return 6;'),('Family h;int t=0,m=0;', 'if(!selected.count(row)){row++;continue;}\n   Family h;int t=0,m=0;')]
 for a,b in reps:assert s.count(a)==1;s=s.replace(a,b)
 (w/'solver.cpp').write_text(s);(w/'ids').write_text(''.join(str(i)+'\n' for i in range(first,stop)));run('c++','-O3','-std=c++20','solver.cpp','-o','solver',cwd=w)
 with (w/'rows.tsv').open('w') as f:run('./solver','input.bin','labels','ids','300000000',cwd=w,stdout=f)
 rows=[[int(y) for y in l.split()] for l in (w/'rows.tsv').read_text().splitlines()];assert [r[0] for r in rows]==list(range(first,stop))
 def bucket(b):
  assert len(b)%19==0;z=collections.defaultdict(list)
  for j in range(0,len(b),19):
   v=b[j:j+19];i=int.from_bytes(v[:2],'little')
   if first<=i<stop:z[i].append(v)
  return z
 gold=bucket(lzma.decompress((w/'primary.links.xz').read_bytes()));go=[json.loads(l) for l in lzma.decompress((w/'primary.rows.xz').read_bytes()).splitlines()];actual=bucket((w/'labels').read_bytes())
 for i,_,num,abort in rows:
  assert go[i]['row']==i and go[i]['complete'] and len(gold[i])==go[i]['positives'] and num==len(actual[i]) and num==len(set(actual[i]))
  if abort:assert set(actual[i])<=set(gold[i])
  else:assert sorted(actual[i])==sorted(gold[i])
 return {'schema':'w67-independent-unique405-set-replay-v1','input_raw_sha256':sha(raw),'compiled_cpp_sha256':sha(s.encode()),'nodes':sum(r[1] for r in rows),'node_limit_per_row':300000000,'unresolved':[i for i,_,_,a in rows if a],'labelled':sum(r[2] for r in rows),'complete_exact_label_sets':sum(not r[3] for r in rows),'files':compress(w,['rows.tsv','labels'])}
def main():
 p=argparse.ArgumentParser();p.add_argument('cohort',choices=list(OBJECTS));p.add_argument('shard',type=int);p.add_argument('--shards',type=int,default=32);p.add_argument('--work',type=Path,default=Path('results'));a=p.parse_args();assert 0<=a.shard<a.shards
 n={'unique335':958,'independent405':2028}[a.cohort];lo=n*a.shard//a.shards;hi=n*(a.shard+1)//a.shards;w=a.work.resolve();w.mkdir(exist_ok=True,parents=True);materialize(w,OBJECTS[a.cohort]);q=(unique335 if a.cohort=='unique335' else independent405)(w,lo,hi);q.update({'cohort':a.cohort,'first':lo,'stop':hi,'input_pins':OBJECTS[a.cohort]});(w/'receipt.json').write_text(json.dumps(q,indent=2)+'\n');print(json.dumps({k:v for k,v in q.items() if k not in ['files','input_pins']}));return bool(q['unresolved'])
if __name__=='__main__':raise SystemExit(main())

"""Verify coverage, merge exact labelled witnesses, and test each surviving size-484 parent."""
import argparse,collections,hashlib,json,lzma,subprocess
from pathlib import Path
def digest(b):return hashlib.sha256(b).hexdigest()
def main():
 p=argparse.ArgumentParser();p.add_argument('inputs',type=Path);p.add_argument('out',type=Path);p.add_argument('--first',type=int,default=0);p.add_argument('--stop',type=int,default=35541);p.add_argument('--shards',type=int,default=32);p.add_argument('--git',type=Path);a=p.parse_args()
 a.out.mkdir(parents=True,exist_ok=True);out=a.out.resolve();a.inputs=a.inputs.resolve();ids=set();archive=[];origins=[];holes=[];totalnodes=0;positive=0;ranges=[]
 for path in sorted(a.inputs.rglob('receipt.json')):
  m=json.loads(path.read_bytes());assert m['schema']=='w67-saturated335desc404-to-saturated484-shard-v1' and m['source_catalogue_sha256']=='95b040dfc6d7313d1b955062cf702a3d291b6493c39b628401bc88eee22f3532' and m['object_pins']['enum.c']=='cc979e12b12f9dd76be134eae146583ed6ceb634'
  rr=(path.parent/'rows.jsonl.xz').read_bytes();vv=(path.parent/'verified.jsonl.xz').read_bytes();assert digest(rr)==m['rows_xz_sha256'] and digest(vv)==m['verified_xz_sha256']
  rows=[json.loads(z) for z in lzma.decompress(rr).splitlines()];labels=[json.loads(z) for z in lzma.decompress(vv).splitlines()];start,stop=m['first'],m['stop'];assert [z['row'] for z in rows]==list(range(start,stop));ranges.append((start,stop));assert not ids.intersection(range(start,stop));ids.update(range(start,stop))
  counts=collections.Counter(z['parent'] for z in labels);assert len(labels)==m['labelled_positive'] and all(z['positives']==counts[z['row']] for z in rows);assert [z['row'] for z in rows if not z['complete']]==m['unresolved']
  for v in labels:assert start<=v['parent']<stop and len(bytes.fromhex(v['canonical_le']))==102 and sorted(bytes.fromhex(v['pi']))==list(range(18))
  holes+=m['unresolved'];totalnodes+=m['nodes'];positive+=len(labels);origins+=labels;archive.append({'range':[start,stop],'receipt_sha256':digest(path.read_bytes()),'rows_xz_sha256':digest(rr),'verified_xz_sha256':digest(vv)})
 assert len(ranges)==a.shards and ids==set(range(a.first,a.stop));origins.sort(key=lambda z:(z['parent'],z['link_le']));assert len({(z['parent'],z['link_le']) for z in origins})==len(origins)
 families=sorted({bytes.fromhex(z['canonical_le']) for z in origins});idx={v:i for i,v in enumerate(families)}
 for v in origins:v['class_id']=idx[bytes.fromhex(v['canonical_le'])]
 (out/'families.bin').write_bytes(b''.join(families));(out/'labelled-origins.jsonl.xz').write_bytes(lzma.compress(b''.join((json.dumps(z,separators=(',',':'))+'\n').encode() for z in origins)))
 with (out/'input.txt').open('w') as f:
  for i,b in enumerate(families):print(i,format(int.from_bytes(b,'little'),'0816b')[::-1],file=f)
 oid='e25460ca11995e36357fb83db8180822b8e36e9e';repo=(a.git or out/'objects.git').resolve()
 if not repo.exists():subprocess.run(['git','init','-q','--bare',str(repo)],check=True)
 if subprocess.run(['git','-C',str(repo),'cat-file','-e',oid],stderr=subprocess.DEVNULL).returncode:subprocess.run(['git','-C',str(repo),'fetch','-q','--no-tags','--depth=1','https://github.com/tharunekam/math-work.git',oid],check=True)
 (out/'check.c').write_bytes(subprocess.check_output(['git','-C',str(repo),'cat-file','blob',oid]));subprocess.run(['cc','-O3','-std=c11','check.c','-o','check'],cwd=out,check=True)
 with (out/'parents-90.jsonl').open('w') as f:subprocess.run(['./check','input.txt','25000000'],cwd=out,stdout=f,check=True)
 lines=(out/'parents-90.jsonl').read_text().splitlines();witness=[x for x in lines if x.startswith('WITNESS ')];checks=[json.loads(z) for z in lines if not z.startswith('WITNESS ')];assert [r['row'] for r in checks]==list(range(len(families)))
 summary={'schema':'w67-saturated335desc404-to-saturated484-aggregate-v1','scope':'All selected saturated 404-edge 17-point source classes having a 335-edge 16-vertex deletion, all saturated 484-edge 18-point extensions having no 405-edge deletion, all deduplicated positive parents screened for a 574-edge 19-point extension with maximum deletion 484.','source_range':[a.first,a.stop],'source_classes':len(ids),'parent_shards':sorted(archive,key=lambda z:z['range']),'unresolved_sources':sorted(holes),'source_search_nodes':totalnodes,'labelled_484':positive,'distinct_484':len(families),'source_family_mask_sha256':digest(b''.join(families)),'zero_link':sum(t['complete'] and t['positives']==0 for t in checks),'screen_nodes':sum(t['nodes'] for t in checks),'unresolved_484':[t['row'] for t in checks if not t['complete']],'explicit_574_witnesses':witness,'screen_source':oid,'direct_ledger_sha256':digest((out/'parents-90.jsonl').read_bytes()),'labelled_origins_xz_sha256':digest((out/'labelled-origins.jsonl.xz').read_bytes())}
 (out/'receipt.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({k:summary[k] for k in ('source_classes','unresolved_sources','labelled_484','distinct_484','zero_link','unresolved_484','explicit_574_witnesses')}));return bool(holes or summary['unresolved_484'] or witness)
if __name__=='__main__':raise SystemExit(main())

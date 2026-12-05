"""Classify literal target entries on the full pinned PR roster, retaining unknowns."""
from collections import Counter, defaultdict
import gzip,hashlib,json,sqlite3,sys,zipfile
from pathlib import Path
base=Path(__file__).resolve().parent; work=base.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
old=work/'native-small-sample/15917524506.zip';audit=work/'shared-w68-receipts/w68-eligibility-47498682840-1.zip'
assert sha(old)=='247e906dfde8254e9606978521664e680d0c675c683c832b7b6dccb90a10dd91'
assert sha(audit)=='88823c40ca1b5857898f904606284aa0ac4fa56ca437c9fd8c0f2ed491391193'
stamp=sys.argv[1] if len(sys.argv)>1 else '1019';roots=json.loads((base/'eight-scope.json').read_text())['targets'];dirs=('proofs','reductions','statements')
with zipfile.ZipFile(old) as z:
 db=sqlite3.connect(':memory:');db.deserialize(z.read('cache.sqlite'));commits=dict(db.execute('select oid,root from commits'));db.close()
 baseline={'open':{},'merged':{}}
 for line in z.open('inventories.jsonl'):
  s,n,h=json.loads(line)
  for lane in baseline:
   if s in ('lefttosolve2/'+lane,'lefttosolve2/'+lane+'_delta'): baseline[lane][n]=h
with zipfile.ZipFile(audit) as z:
 db=sqlite3.connect(':memory:');db.deserialize(z.read('cache.sqlite'))
 rootdir={oid:json.loads(data) for oid,data in db.execute("select oid,data from trees where kind='root'")}
 # Entries for all exact proof and statement filenames, plus non-padded direct R numbers, of the FOUR original roots.
 four={d:{oid:json.loads(data) for oid,data in db.execute('select oid,data from trees where kind=?',(d,))} for d in dirs};db.close()
full={d:{} for d in dirs};native_paths={};native_eight_sources={}
for f in sorted(base.glob('git-native-eight-*.jsonl.gz')):
 with gzip.open(f,'rt') as stream:
  for line in stream:
   row=json.loads(line);h=row['revision'];rt=row['root'];assert h not in commits or commits[h]==rt;commits[h]=rt
   if rt in rootdir:assert rootdir[rt]==row['directories']
   rootdir[rt]=row['directories'];native_paths[h]=row['paths']
   for d,oid in row['directories'].items():
    if d not in dirs:continue
    entries={k:v for k,v in row['paths'].items() if k.startswith(d+'/')};assert oid not in full[d] or full[d][oid]==entries;full[d][oid]=entries
 native_eight_sources[f.name]=sha(f)
shards={};pilot={}
for path in sorted((work/'w68-historical-aliases').glob('*/observations.jsonl')):
 for line in path.open():
  row=json.loads(line);oid=row['oid'];entries={'reductions/'+f:{'mode':m,'object':h} for f,m,h in row['matches']}
  if oid in full['reductions']:assert full['reductions'][oid]==entries
  full['reductions'][oid]=entries
 shards[str(path.relative_to(work))]=sha(path)
current=json.loads((base/'live-canonical-ref.json').read_text())['version'];canonical=native_paths[current]
ledger=work/'w68-root-dispositions/certified-single-pr-union.jsonl.gz';batch=work/'shared-w68-receipts/w68-open-batch-paths-47495522049-1.zip'
cert={};
with gzip.open(ledger,'rt') as stream:
 for line in stream:
  r=json.loads(line);cert[(r['pr'],r['head'])]=[r['file']]
with zipfile.ZipFile(batch) as z,gzip.open(z.open('pr-paths.jsonl.gz'),'rt') as stream:
 for line in stream:
  r=json.loads(line);cert[(r['pr'],r['head'])]=r['paths']
def matches(path,target,d):
 if d=='reductions':
  p='reductions/'+target+'.R';return path.startswith(p) and path.endswith('.lean') and path[len(p):-5].isdigit()
 return path==d+'/'+target+'.lean'
# A cached tree has a single path result per scope. Cache the six possible predicates per directory.
analysis={}
def inspect(ti,d,oid):
 key=(ti,d,oid)
 if key in analysis:return analysis[key]
 if oid is None:entries={};proven=True
 elif oid in full[d]:entries=full[d][oid];proven=True
 elif ti<4 and oid in four[d]:entries=four[d][oid];proven=d!='reductions'
 else:entries={};proven=False
 t=roots[ti];sel={p:e for p,e in entries.items() if matches(p,t,d)};expected={p:e for p,e in canonical.items() if matches(p,t,d)}
 pos={p:e for p,e in sel.items() if e!=expected.get(p)};absent=bool(proven and set(expected)-set(sel));out=(proven,pos,absent);analysis[key]=out;return out
report={'as_of':json.loads((base/('tail-'+stamp+'-pulls.json')).read_text())['end'],'scope':'Immutable head/merge tree membership on the full reconstructed roster. Post-baseline changed-PR checks are only one input. Inherited path presence and historical registered-statement absence are distinct from a fully verified PR diff. Historical alias shards test official R1..99, including R01..09.','baseline_cutoff':'2026-12-03T00:00:00Z','original_archives':{old.name:sha(old),audit.name:sha(audit)},'current_main':current,'full_eight_native_sources':native_eight_sources,'historical_reduction_shards':shards,'full_directories':{d:len(v) for d,v in full.items()},'lanes':{}}
for lane in ('open','merged'):
 file=base/f'actual-tail-{stamp}-{lane}.tsv.gz'; counts={t:Counter() for t in roots};positive=[];diffhits=[];with_old=missing_root=0
 with gzip.open(file,'rt') as stream:
  for line in stream:
   n,rev=line.strip().split('\t');n=int(n);rt=commits.get(rev);dd=rootdir.get(rt);oldpair=baseline[lane].get(n)==rev;with_old+=oldpair
   if dd is None:missing_root+=1
   files=cert.get((n,rev)) if lane=='open' else None
   for ti,t in enumerate(roots):
    stats=counts[t];stats['members']+=1;stats['baseline_unchanged_pairs']+=oldpair
    if files is not None:
     stats['has_immutable_historical_full_diff_or_single_file_certificate']+=1
     hit=[p for p in files if any(matches(p,t,d) for d in dirs)]
     if hit:diffhits.append({'number':n,'revision':rev,'target':t,'paths':hit})
    if dd is None:continue
    all_known=True;any_pos=False;any_absent=False
    for d in dirs:
     known,pos,absent=inspect(ti,d,dd.get(d));all_known &= known;any_pos |= bool(pos);any_absent |= absent
     stats[d+'_complete_exact_membership']+=known
     if pos:
      positive.append({'number':n,'revision':rev,'baseline_unchanged':oldpair,'target':t,'root':rt,'directory':d,'directory_tree':dd.get(d),'entries':pos});stats[d+'_noncanonical_present']+=1
     if absent:stats[d+'_canonical_entries_absent_at_revision']+=1
    stats['all_three_directories_fully_checked']+=all_known;stats['incomplete_head_membership']+=not all_known;stats['fully_checked_identical_targets']+=all_known and not any_pos and not any_absent;stats['positive_member']+=any_pos
 report['lanes'][lane]={'roster':file.name,'roster_sha256':sha(file),'members':counts[roots[0]]['members'],'baseline_unchanged':with_old,'missing_root_mapping':missing_root,'by_target':counts,'positive_head_entries':positive,'historical_diff_positive':diffhits}
out=base/f'full-baseline-join-{stamp}.json';out.write_text(json.dumps(report,indent=2)+'\n');print('report',sha(out));
for lane,v in report['lanes'].items():
 print(lane,v['members'],v['baseline_unchanged'],'positives',[(r['number'],r['directory'],r['target']) for r in v['positive_head_entries']][:40]);print('coverage',[v['by_target'][t]['all_three_directories_fully_checked'] for t in roots]);print('diff positives',v['historical_diff_positive'][:5]);

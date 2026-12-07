"""Bind every captured PR and head pair to an actual patch or an original immutable source tree."""
from collections import Counter
from datetime import datetime,timezone
from pathlib import Path
import gzip,hashlib,json

W=Path(__file__).resolve().parents[1];D=W/'clearance-0143';root=W.parent;reg=root/'dec6-registry';prior=root/'w870'
target=json.loads((W/'partition/verification.json').read_bytes())['problem']
parts=target.split('.');direct={'proofs/'+'.'.join(parts[:k])+'.lean'for k in range(2,len(parts)+1)if k==2 or parts[k-1].startswith('H')}
def marked(path):return path in direct or path.startswith(('proofs/'+target+'.','reductions/'+target+'.'))
def raw(p):return json.loads(gzip.decompress(p.read_bytes()) if p.suffix=='.gz'else p.read_bytes())
def lines(p):return [json.loads(l)for l in p.read_bytes().splitlines()if l.endswith(b'}')]if p.is_file()else []
rosters=[reg/('clearance-'+n+'-roster.json')for n in ('2318','2330','2348','0009')]
rosters.extend(p/'clearance-roster.json'for p in [prior/'release-0103',prior/'release-0119',D,*[reg/'next-leaf-reads'/('clearance-'+v)for v in ('0155','0214','0220','0236')]])
names={(r['number'],r['headSha']) for p in rosters for r in raw(p)['rows']}
bound={};hit={};dirs={};headDir={};inputs={}
def add(k,how,ev,paths):
    if k not in names:return
    good=set(p for p in paths if marked(p))
    if k in hit:assert hit[k]==good,(k,hit[k],good)
    hit[k]=good;bound[k]=[how,ev]
for p in [D/'green-joined.json.gz',D/'Green14.W_3_15-COMPLETE-0143.json.gz',*[D/('green-post-'+s+'.json.gz')for s in ('0155','0214','0220','0236')]]:
    if not p.exists():continue
    data=p.read_bytes();j=json.loads(gzip.decompress(data))
    assert j.get('candidate',j.get('exact_target',j.get('target')))==target
    vh={(n,h):v for n,h,v in j.get('matches',j.get('guarded_matches',[]))}
    for n,h,kind,e in j['bindings']:
        add((n,h),kind,e,vh.get((n,h),[]))
        if isinstance(e,dict)and 'proofs'in e and 'reductions'in e:
            headDir[h]={f:e[f]for f in ('proofs','reductions')}
    inputs[p.name]=hashlib.sha256(data).hexdigest()
# A tree is the complete source at an exact commit, so its binding may also cover a
# different PR that genuinely carries the identical commit. A PR patch is never shared.
for p in [D/'small-family-dirs.jsonl',D/'green-filename-coverage.jsonl',D/'adjacent-source-directories.jsonl']:
    for v in lines(p):dirs[v['oid']]=v['names']
maps=[reg/('clearance-'+n+'-native.json')for n in ('2318','2330','2348','0009')]
for p in maps:
    headDir.update(raw(p)['source_directories'])
for p in [D/'roots-for-green.jsonl',prior/'release-0103/original-tree-results.jsonl',prior/'release-0119/original-tree-results.jsonl',D/'original-tree-results.jsonl']:
    for v in lines(p):
        value=v.get('dirs',v.get('source_directories'))
        if value:headDir[v['head']]=value
for n in ('0155','0214','0220','0236'):
    S=reg/'next-leaf-reads'/('clearance-'+n)
    for p in [S/'original-sources.jsonl',S/'original-tree-results.jsonl']:
        for v in lines(p):
            value=v.get('folders',v.get('source_directories'))
            if value:headDir[v['head']]=value
for p in [*[reg/('clearance-'+n+'-all-paths.jsonl')for n in ('2318','2330','2348','0009')],*[p.parent/'clearance-all-paths.jsonl'for p in rosters[4:]]]:
    for v in lines(p):
        if v.get('exact') and v['source']==v['tip']:
            add((v['pr'],v['source']),'checked_pr_head_patch',v['sha256'],v['filenames'])
p=D/'sealed-current-filenames.json.gz'
if p.exists():
    v=raw(p);digest=hashlib.sha256(p.read_bytes()).hexdigest()
    for row in v['rows']:add((row['pr'],row['head']),'double_bracketed_original_pr_filenames',digest,row['files'])
for n,h in sorted(names):
    d=headDir.get(h,{})
    if all(d.get(f)in dirs for f in ('proofs','reductions')):
        b={f:d[f]for f in ('proofs','reductions')}
        add((n,h),'complete_git_directory_names',b,[f+'/'+s for f,v in b.items()for s in dirs[v]])
    elif (n,h) not in bound:
        for (other,hh),(how,ev)in list(bound.items()):
            if hh==h and isinstance(ev,dict) and 'proofs'in ev and 'reductions'in ev:
                add((n,h),'identical_commit_complete_trees',ev,hit[other,hh]);break
missing=sorted(names-bound.keys())
rec={'at':datetime.now(timezone.utc).isoformat(),'range':'2026-12-06T23:00:00Z to 2026-12-07T02:36:00Z','target':target,'distinct_pr_head_pairs':len(names),'distinct_head_commits':len({h for _,h in names}),'checked':len(bound),'unresolved':missing,'matches':[[*k,sorted(v)]for k,v in hit.items()if v],'input_counts':[len(raw(p)['rows'])for p in rosters],'input_receipts_sha256':inputs,'roster_sha256':{str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()for p in rosters},'methods':Counter(x[0]for x in bound.values()),'bindings':[[*k,*v]for k,v in sorted(bound.items())]}
out=D/'green-joined-through-0236.json.gz';out.write_bytes(gzip.compress((json.dumps(rec,separators=(',',':'))+'\n').encode(),mtime=0))
print(rec['checked'],len(names),rec['distinct_head_commits'],len(missing),rec['matches'],hashlib.sha256(out.read_bytes()).hexdigest(),flush=True)

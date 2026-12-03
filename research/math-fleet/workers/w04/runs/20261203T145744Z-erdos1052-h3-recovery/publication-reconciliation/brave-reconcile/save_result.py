"""Review a fixed fork advertisement against the exact H3 target using only local Git objects."""
from pathlib import Path
import collections
import datetime
import hashlib
import json
import subprocess

r=Path(__file__).resolve().parent
old=r.parents[2]/'w04-browser-rebind/reconcile/fork-heads-second.tsv'
path='proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H2.R1.H3.lean'
needed='842159e2f3c82cd74ea028bdf4c43f8f0d5d7acf'
canonical='refs/heads/math-fleet/proof/8010eff7cd55a1bb017802c62de410e6bbd6e8c55dc51cd31bf792015cabd455'
def refs(p):
 return {ref:sha for sha,ref in (l.split() for l in p.read_text().splitlines()) if ref.startswith('refs/heads/')}
def git(*args, must=True):
 return subprocess.run(['git','--no-lazy-fetch','--no-optional-locks','--git-dir='+str(r/'tips.git'),*args],text=True,capture_output=True,check=must)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
latest=refs(r/'fork-heads.tsv');previous=refs(old)
assert int((r/'ls-remote.exit').read_text())==0 and len(latest)==len((r/'fork-heads.tsv').read_text().splitlines())
by={}
for tip in sorted(set(latest.values())):
 p=git('ls-tree','-r',tip,'--',path,must=False)
 names=sorted(n for n,h in latest.items() if h==tip)
 by[tip]={'branch_names':names,'exact_path':p.stdout.strip() or None,'expected_blob_at_exact_path':p.stdout.startswith('100644 blob '+needed+'\t') if p.returncode==0 else None,'lookup_returncode':p.returncode}
 if p.returncode!=0:by[tip]['lookup_error']=p.stderr.strip()
old_new=[{'branch':n,'previous':previous.get(n),'current':h} for n,h in latest.items() if previous.get(n)!=h]
for d in old_new:
 h=d['current']; raw=git('cat-file','commit',h,must=False)
 if raw.returncode:continue
 header,message=raw.stdout.split('\n\n',1)
 d.update(subject=message.splitlines()[0],root_tree=next(l[5:] for l in header.splitlines() if l.startswith('tree ')),raw_parents=[l[7:] for l in header.splitlines() if l.startswith('parent ')],path_lookup=by[h]['exact_path'])
(r/'tip-tree-audit.json').write_text(json.dumps(by,indent=2)+'\n')
result={'repo':'tharunekam/open-math-agents','first_read_at':(r/'started.txt').read_text().strip(),'advertisement_finished_at':(r/'finished.txt').read_text().strip(),'review_finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'cmd':'git -c credential.helper= -c protocol.version=2 ls-remote --heads https://github.com/tharunekam/open-math-agents.git','native_exit':0,'head_names':len(latest),'distinct_tips':len(by),'head_inventory_sha256':sha(r/'fork-heads.tsv'),'previous_head_count':len(previous),'prior_inventory_sha256':sha(old),'new_or_changed':old_new,'deleted_names':sorted(set(previous)-set(latest)),'canonical_ref':canonical,'canonical_ref_value':latest.get(canonical),'patch_names':[n for n in latest if 'patch-' in n.lower()],'target':path,'expected_blob':needed,'expected_sha256':'c1b93e13b996fa2ab6e5442e7478d5fcfad9d9d500759775fd67fa9137f20360','successful_unique_tip_tree_checks':sum(z['lookup_returncode']==0 for z in by.values()),'unread_tips':[h for h,z in by.items() if z['lookup_returncode']],'tips_with_exact_path':{h:z for h,z in by.items() if z['exact_path']},'tips_with_exact_blob_at_exact_path':[h for h,z in by.items() if z['expected_blob_at_exact_path']],'tip_audit_sha256':sha(r/'tip-tree-audit.json'),'coverage':'All refs/heads advertised in this single public fork snapshot. This covers branch-tip trees, excluding unreferenced objects, tag-only or pull-only refs, historical trees and refs that appeared later.'}
(r/'receipt.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({n:result[n] for n in ['head_names','distinct_tips','successful_unique_tip_tree_checks','unread_tips','patch_names','tips_with_exact_path','new_or_changed']},indent=2))

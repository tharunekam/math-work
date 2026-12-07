"""Apply the exact verified-input threshold edits without modifying any cache or PLift checkpoint."""
from pathlib import Path
import argparse,hashlib,json
from difflib import SequenceMatcher
here=Path(__file__).resolve().parent
old=(here/'PriorLifted.lean').read_text()
prior=(here.parent/'abstract-product/candidate.lean').read_text()
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--factors',action='store_true',help='use direct proper divisors for every positive hit')
args=args.parse_args()
base='FactoredIsolated.lean' if args.factors else 'CachedIsolated.lean'
final='ElidedFactoredIsolated' if args.factors else 'ElidedCachedIsolated'
new=(here/base).read_text()
h=lambda s:hashlib.sha256(s.encode()).hexdigest()
assert h(old)=='e0cd8ed24b8d89ee91226847d30bf059c89cceaa27309f23dcfa2ac56641ea33'
assert h(prior)=='b4dbb55a8d0d37dd2af07287f512ee0da9d5b454876f7decd80af4b6e7a48504'
assert h(new)==('14bbdf11e1213d2146bdf5bb2f6df6f70b657a4c62d28bebe543bfba4c8d6fc9' if args.factors else '65a380587f006a1fb5d45abec6a79d0cdcf56018bfd7df9c9bad0ea69e79e330')
def ec(a,b):
 global new
 assert new.count(a)==1,a[:100]
 new=new.replace(a,b,1)
# Reuse only the changed mathematical expressions. Differences in packet layout and
# cache generation elsewhere in the archive are intentional.
# Compute nonoverlapping changes using the original source as an anchor. Keep up to
# four unchanged lines on either side to make an insertion location unambiguous.
A=old.splitlines(keepends=True);B=prior.splitlines(keepends=True)
edits=[]
for group in SequenceMatcher(None,A,B,autojunk=False).get_grouped_opcodes(2):
 i,j=group[0][1],group[-1][2];l,r=group[0][3],group[-1][4]
 pre=''.join(A[i:j]);post=''.join(B[l:r])
 assert new.count(pre)==1,(i,j,pre[:100])
 ec(pre,post)
 edits.append({'old_lines':[i+1,j],'new_lines':[l+1,r],'before_sha256':h(pre),'after_sha256':h(post)})
assert new.count('let lower := activeLower l b D xs')>=1
assert new.count('successorList l b D xs r.cutoff')==2
assert ('private theorem guardedResidual_sound' if args.factors else 'private theorem ok1279 :') in new
assert new.count('passed : PLift')==3
assert new.count('theorem OMA.solution')==1
data=new.encode();assert len(data)<=524288
(here/(final+'.lean')).write_bytes(data)
res={'source_bytes':len(data),'source_blob':hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest(),
 'source_sha256':h(new),'patch_groups':edits,'base_source':h((here/base).read_text()),
 'terminal_donor_sha256':h(prior),'stock_limit_bytes':524288,'remaining':'Kernel check of the generic cutoff and improved cache, then unchanged official stock verification of this exact complete file.'}
(here/('elided-factored-isolated.json' if args.factors else 'elided-cached-isolated.json')).write_text(json.dumps(res,indent=2)+'\n')
print(res['source_bytes'],res['source_blob'],len(edits))


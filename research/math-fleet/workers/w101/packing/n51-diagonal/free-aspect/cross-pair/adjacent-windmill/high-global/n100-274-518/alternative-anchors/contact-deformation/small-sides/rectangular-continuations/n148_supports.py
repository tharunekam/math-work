"""Collect exact realizable oblong leaf inventories for the four N=100 side pairs."""
import collections, gzip, hashlib, itertools, json, os, pathlib, subprocess, time, sys
from array import array
p=pathlib.Path(__file__).resolve().parent
git=['git']
if os.environ.get('W101_GIT_DIR'):git+=['--git-dir='+os.environ['W101_GIT_DIR']]
core=git+['cat-file','blob']
def blob(sha):
 raw=subprocess.check_output(core+[sha])
 assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==sha
 return raw
if os.environ.get('W101_ANCHOR_JSON'):
 anchor_bytes=pathlib.Path(os.environ['W101_ANCHOR_JSON']).read_bytes()
else:
 import zipfile,io
 anchor_ref='8f932ae84732595975e5a42125da66cc10b34874:research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/jandhyala-lifts/free-rectangle/three-panel-prefix/n100/n100-physical-pairs.zip'
 archive=subprocess.check_output(git+['show',anchor_ref])
 assert hashlib.sha256(archive).hexdigest()=='b51a41106a6f10ccefefa3a5f1f9a03b14863aeea21cb33fca31ef7181b4c3aa'
 anchor_bytes=zipfile.ZipFile(io.BytesIO(archive)).read('n100-all-pair-anchors.json')
assert hashlib.sha256(anchor_bytes).hexdigest()=='260abca215397e1a7b93b1258caaf2252b8e97a6a50ac896ee5a3e59b8c606ca'
all_anchors=json.loads(anchor_bytes)
prior=json.loads(blob('53b3bf8cbc46d64f027a9fb176d1fb28b990c1e7'))
sources=prior['metrics']['ruleFiles']
rawrules={}
def add(parent,mask,where):
 word=int(mask,16)
 assert word and word.bit_length()<parent
 rawrules.setdefault((parent,word),where)
for idx,(name,sha) in enumerate(sources):
 data=blob(sha)
 d=json.loads(data)
 if 'newOblongs' in d:
  for j,a in enumerate(d['newOblongs']):add(*a['record'][:2],(idx,j))
 else:
  for j,a in enumerate(d['rows']):add(*a[:2],(idx,j))
  if 'newResta199Rule' in d:
   a=d['newResta199Rule'];add(a['parent'],a['mask'],(idx,-1))
assert len(rawrules)==130935,len(rawrules)
additions={}
for name in sys.argv[3:]:
 path=pathlib.Path(name);data=path.read_bytes();obj=json.loads(data)
 additions[path.name]=hashlib.sha256(data).hexdigest()
 for j,(parent,mask,*_) in enumerate(obj['rows']):
  add(parent,mask,(name,j))

rules=[]
for (parent,word),where in sorted(rawrules.items()):
 labels=[];v=word
 while v:
  b=v&-v;v-=b;labels.append(b.bit_length())
 rules.append((parent,tuple(reversed(labels)),where))
boards=json.loads((p/'six-350-physical-boards.json').read_bytes())['boards']
rows=[]
for b in boards:
 raw=((1<<148)-1)^int(b['mask'],16)
 options={k:{1<<(k-1)} for k in range(1,149) if raw>>(k-1)&1}
 skipped=[];counts=[]
 for parent,children,origin in rules:
  if any(k not in options for k in children): continue
  possible={0}
  for choice in sorted((options[k] for k in children),key=len):
   possible={x|y for x in possible for y in choice if not x&y}
   if not possible:break
   if len(possible)>100000:
    skipped.append((parent,len(possible)));possible=set(sorted(possible)[:100000])
  if possible:options.setdefault(parent,set()).update(possible)
 groups={}
 for parent,words in options.items():
  for w in words:
   if w.bit_count()>1:
    assert w&raw==w and sum(k*(k+1) for k in range(1,149) if w>>(k-1)&1)==parent*(parent+1)
    groups.setdefault(w,set()).add(parent)
 # Distinct labels have distinct oblong areas, so a given raw support determines its parent.
 assert all(len(v)==1 for v in groups.values())
 out=[[next(iter(v)),format(w,'x'),w.bit_count()] for w,v in groups.items()]
 rows.append({'first':b['mask'],'count':raw.bit_count(),'caps':skipped,'supports':out})
 print(b['mask'],raw.bit_count(),len(out),len(skipped),flush=True)
(p/'n148-exact-oblong-supports.json').write_text(json.dumps({'N':148,'side':990,'directRuleCount':len(rules),'sources':sources,'additions':additions,'rows':rows},separators=(',',':'))+'\n')

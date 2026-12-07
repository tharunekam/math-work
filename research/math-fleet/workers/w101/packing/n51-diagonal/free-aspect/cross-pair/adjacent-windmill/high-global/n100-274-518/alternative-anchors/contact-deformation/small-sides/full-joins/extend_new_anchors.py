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
points=[]
full=(1<<100)-1
new_path=pathlib.Path(os.environ['W101_NEW_ANCHORS'])
new_data=json.loads(gzip.decompress(new_path.read_bytes()))['newAnchors']
extra={}
for src in json.loads(os.environ.get('W101_DEFORMED_ANCHORS','[]')):
 d=json.loads(pathlib.Path(src).read_bytes())
 for small,key,*_ in d['rows']:
  extra.setdefault(small,set()).add(key)
start_positions={}
input_hash=hashlib.sha256()
for side,large in [(350,470),(274,518),(250,530),(166,562),(118,574)]:
 old=set(all_anchors['sides'][str(side)])
 extra_masks={r[0] for r in new_data[str(side)]}|extra.get(side,set())
 masks=sorted(extra_masks-old,key=lambda v:int(v,16))
 start_positions[large]=[len(points),len(masks)]
 for first in masks:
  raw=full^int(first,16)
  assert sum(k*(k+1) for k in range(1,101) if raw>>(k-1)&1)==large**2
  points.append((side,large,first,raw))
  input_hash.update((str(side)+','+first+'\n').encode())
start_id=int(sys.argv[1]);end_id=min(len(points),start_id+int(sys.argv[2]));points=points[start_id:end_id]
outdir=pathlib.Path(os.environ.get("W101_SUPPORT_OUT",p/"exact-side-blocks"));outdir.mkdir(exist_ok=True)
outfile=outdir/("raw-%05d.json.gz"%start_id)
if outfile.exists():print("already complete",start_id);sys.exit(0)
availability=[0]*(max(r[0] for r in rules)+1)
per=[array("I") for _ in points]
for i,(_,_,_,raw) in enumerate(points):
 for k in range(1,101):
  if raw>>(k-1)&1:availability[k]|=1<<i
start=time.monotonic()
for j,(parent,labels,_) in enumerate(rules):
 possible=availability[labels[0]]
 for k in labels[1:]:
  possible&=availability[k]
  if not possible:break
 if not possible:continue
 availability[parent]|=possible
 # Enumerate machine words to avoid long copies for every sparse owner's bit.
 raw=possible.to_bytes((possible.bit_length()+7)//8,'little')
 for b,byte in enumerate(raw):
  while byte:
   z=byte&-byte;byte-=z
   per[8*b+z.bit_length()-1].append(j)
print('prepared',len(points),'inventories,',sum(map(len,per)),'eligible recipe applications',time.monotonic()-start,flush=True)
limit=1024;owners=[];pool={};exact_capped=[];upper=0;richest=0
for i,((side,large,first,raw),indices) in enumerate(zip(points,per)):
 options={k:{1<<(k-1)} for k in range(1,101) if raw>>(k-1)&1}
 caps=set()
 for j in indices:
  parent,children,_=rules[j]
  if any(k not in options for k in children):continue
  choices=sorted((options[k] for k in children),key=len)
  picked={0}
  for choice in choices:
   stage=set()
   for x in picked:
    for y in choice:
     if not x&y:stage.add(x|y)
     if len(stage)>=8192:break
    if len(stage)>=8192:break
   if len(stage)>=8192:caps.add(parent)
   picked=stage
   if not picked:break
  if picked:
   dest=options.setdefault(parent,set());dest.update(picked)
   if len(dest)>limit:
    caps.add(parent);options[parent]=set(sorted(dest)[:limit])
 # A marked owner may have additional sets beyond the budget. All retained sets are genuine.
 ids=[]
 for k,words in sorted(options.items()):
  richest=max(richest,len(words))
  for mask in sorted(words):
   if mask==1<<(k-1):continue
   id=pool.setdefault((k,mask),len(pool));ids.append(id)
 owners.append([side,large,first,format(raw,'x'),ids]);upper+=len(ids)
 if caps:exact_capped.append([start_id+i,sorted(caps)])
 if i and i%6000==0:print('exact',i,len(pool),upper,flush=True)
poolRows=[None]*len(pool)
for (k,mask),i in pool.items():poolRows[i]=[k,format(mask,'x')]
old={str(row[1]):row for row in prior['anchors']}
nmatched=0
oldsets=[(r[0],int(r[1],16)) for r in prior['rows']]
for side,large,first,raw,ids in owners:
 if side!=274 or first not in old:continue
 m=int(raw,16);available={oldsets[j] for j in range(len(oldsets)) if oldsets[j][1]&m==oldsets[j][1]}
 got={(poolRows[j][0],int(poolRows[j][1],16)) for j in ids}
 assert (available<=got if additions else available==got),(first,len(available),len(got))
 nmatched+=1
summary=dict(sourceHash=hashlib.sha256(anchor_bytes).hexdigest(),recipeCount=len(rules),anchors=len(points),candidateRecipes=sum(map(len,per)),exactOccurrences=upper,directAdditions=additions,distinctSupports=len(pool),maxOptionsPerParent=richest,above512=exact_capped,old748Matched=nmatched,sources=sources)
summary['inputOrdinalSha256']=input_hash.hexdigest()
summary['sideRanges']=start_positions
summary['start']=start_id
summary['end']=end_id
temp=outfile.with_suffix('.tmp.gz')
with gzip.open(temp,'wt',compresslevel=3,encoding='utf-8') as stream:
 json.dump(dict(summary=summary,pool=poolRows,owners=owners),stream,separators=(',',':'))
 stream.write('\n')
os.replace(temp,outfile)
print('FINAL',json.dumps({k:v if k!='above512' else len(v) for k,v in summary.items() if k!='sources'}),flush=True)

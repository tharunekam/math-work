"""Expand the archived rectangular donors into disjoint subsets of oblongs 4..28."""
import base64,gzip,hashlib,json,pathlib,subprocess,zlib
p=pathlib.Path(__file__).resolve().parent
full=(1<<28)-(1<<3)
git=['git','--git-dir='+str(p.parent/'w101-remote-write')]
ref='7188efa9976aa8dcb5e473926feeea287de2f2e7'
path='research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/descendant-rectangles/manifest.json'
manifest=json.loads(subprocess.check_output(git+['show',ref+':'+path]))
opts={k:[1<<(k-1)] for k in range(4,29)}
for line in gzip.decompress((p/'shift-closure/owner-90004.done.gz').read_bytes()).decode().splitlines():
 k,h=line.split()
 assert k!='cap'
 opts.setdefault(int(k),[]).append(int(h,16))
possible=sum(1<<(k-1) for k in opts);seen={};counts={'lines':0,'dimensions':0,'labels':0,'decorations':0}
def consider(w,h,mask,source):
 counts['lines']+=1
 if max(w,h)>90:return
 counts['dimensions']+=1
 if mask&possible!=mask:return
 counts['labels']+=1
 parts=[]
 while mask:
  b=mask&-mask;mask^=b;parts.append(b.bit_length())
 parts.sort(key=lambda k:len(opts[k])); choices=[]
 def visit(i,current):
  if i==len(parts):
   counts['decorations']+=1
   key=(min(w,h),max(w,h),current)
   if key not in seen:seen[key]=[source,[c[:] for c in choices]]
   return
  k=parts[i]
  for m in opts[k]:
   if current&m:continue
   choices.append([k,format(m,'x')]);visit(i+1,current|m);choices.pop()
 visit(0,0)
for name,sha in manifest['sourceDonors']:
 blob=subprocess.check_output(git+['cat-file','blob',sha])
 assert hashlib.sha1(b'blob '+str(len(blob)).encode()+b'\0'+blob).hexdigest()==sha
 for j,line in enumerate(zlib.decompress(base64.b64decode(blob),-15).splitlines()):
  if line:
   w,h,mask=line.split();consider(int(w),int(h),int(mask,16),[name,sha,j])
archive=counts['lines'];raw=(p.parent/'w101-pattern/raw-panels.json').read_bytes()
for i,(w,h,m,*_) in enumerate(json.loads(raw)):consider(w,h,int(m,16),['raw-panels.json',hashlib.sha256(raw).hexdigest(),i])
out={'source':ref,'archivedLines':archive,'counts':counts,'results':[[w,h,format(m,'x'),v] for (w,h,m),v in sorted(seen.items())]}
with gzip.open(p/'shift-90-expanded-rectangles.json.gz','wt',compresslevel=6) as f:json.dump(out,f,separators=(',',':'))
print(archive,counts,len(seen),sum(w==h for w,h,m in seen),flush=True)

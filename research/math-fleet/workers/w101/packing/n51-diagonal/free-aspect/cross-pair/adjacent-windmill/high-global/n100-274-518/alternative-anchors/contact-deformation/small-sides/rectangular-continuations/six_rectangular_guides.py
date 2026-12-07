"""Find rectangular diagrams on any of the six registered side-350 complements."""
import base64,hashlib,json,os,pathlib,subprocess,zlib
p=pathlib.Path(__file__).resolve().parent
g=['git','--git-dir='+os.environ.get('W101_GIT_DIR', subprocess.check_output(['git','rev-parse','--absolute-git-dir'],text=True).strip())]
manifest=json.loads(subprocess.check_output(g+['show','7188efa9976aa8dcb5e473926feeea287de2f2e7:research/math-fleet/workers/w101/packing/n51-diagonal/free-aspect/cross-pair/adjacent-windmill/high-global/n100-274-518/alternative-anchors/descendant-rectangles/manifest.json']))
boards=json.loads((p.parent/'six-350-physical-boards.json').read_bytes())['boards']
res=[((1<<100)-1)^int(b['mask'],16) for b in boards]
extra=int('4000c0008051014420',16)
seen=[{} for _ in boards]
n=0
for name,sha in manifest['sourceDonors']:
 blob=subprocess.check_output(g+['cat-file','blob',sha]);assert hashlib.sha1(b'blob '+str(len(blob)).encode()+bytes([0])+blob).hexdigest()==sha
 for line_no,line in enumerate(zlib.decompress(base64.b64decode(blob),-15).splitlines()):
  if not line:continue
  x,y,h=line.split();W,H=int(x),int(y);w=int(h,16);n+=1
  if max(W,H)>470:continue
  for i,owner in enumerate(res):
   if w&owner==w:
    seen[i][W,H,w]=[name,sha,line_no,[]];continue
   if i==4 and w>>(127-1)==1:
    small=w^(1<<(127-1));q=small|extra
    if not small&extra and q&owner==q:
     seen[i][W,H,q]=[name,sha,line_no,[[127,format(extra,'x')]]]
out={'sourceLines':n,'inputSources':manifest['sourceDonors'],'owners':[{'mask':b['mask'],'rectangles':[[W,H,format(q,'x'),src] for (W,H,q),src in sorted(d.items())]} for d,b in zip(seen,boards)]}
(p/'six-rectangular-guides.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print(n,[len(d) for d in seen])

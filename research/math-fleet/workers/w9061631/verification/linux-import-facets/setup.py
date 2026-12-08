from pathlib import Path
import argparse,collections,functools,json,re
p=argparse.ArgumentParser();p.add_argument('input',type=Path);p.add_argument('output',type=Path);p.add_argument('--name');p.add_argument('--package');p.add_argument('--formal',type=Path);p.add_argument('--view',type=Path);args=p.parse_args()
base=Path(__file__).resolve().parent;formal=(args.formal or base/'formal').resolve();pkgs=list((formal/'.lake/packages').iterdir());view=(args.view or base/'read-only-lean-path').resolve()
pat=re.compile(r'^\s*((?:(?:public|private|meta|all)\s+)*)import\s+((?:(?:all|meta)\s+)*)([A-Za-z0-9_.]+)\b')
def header(src):
 text=src.read_text()
 lines=[];depth=0;isMod=False
 for raw in text.splitlines():
  clean=[];i=0
  while i<len(raw):
   if raw.startswith('/-',i):depth+=1;i+=2
   elif depth and raw.startswith('-/',i):depth-=1;i+=2
   elif depth:i+=1
   elif raw.startswith('--',i):break
   else:clean.append(raw[i]);i+=1
  line=''.join(clean).strip()
  if not line:continue
  if line=='module':isMod=True;continue
  if line=='prelude':continue
  if not pat.match(line):break
  lines.append(line)
 ls=lines;result=[]
 for l in ls:
  if not l or l in ('module','prelude'):continue
  m=pat.match(l)
  if not m:break
  flags=(m[1]+m[2]).split(); result.append((m[3],not isMod or 'public' in flags,'all' in flags,'meta' in flags))
 return isMod,result
@functools.cache
def modsrc(n):
 rel=Path(*n.split('.')).with_suffix('.lean')
 return next((p/rel for p in pkgs if (p/rel).is_file()),None)
@functools.cache
def inp(n):return header(modsrc(n))
def arts(n,all):
 rp=view/Path(*n.split('.')); get=lambda ext:str(rp)+'.'+ext;paths=[get('olean')];assert Path(paths[0]).is_file(),n
 if not inp(n)[0]:return [paths]
 paths+=[get('olean.server')];paths+=[get('olean.private')] if all else []
 facts=[paths,[get('ir.sig'),get('ir')]]
 for a in facts:
  for f in a: assert Path(f).is_file(),f
 return facts
rootmod,initial=header(args.input);legacy=not rootmod
states={};out={};todo=collections.deque()
for n,exp,all,meta in initial:
 if modsrc(n):todo.append((n,all or legacy,meta))
while todo:
 n,all,meta=todo.popleft();prev=states.get(n)
 if prev is not None:
  a,b=prev
  if (not all or a) and (not meta or b):continue
  all|=a;meta|=b
 states[n]=(all,meta);out[n]=arts(n,all)
 for d,exp,all2,meta2 in inp(n)[1]:
  reaches=all or exp;nextMeta=meta or (reaches and meta2)
  if (reaches or nextMeta) and modsrc(d):todo.append((d,legacy or all and all2,nextMeta))
owner=next((q.name for q in pkgs if args.input.resolve().is_relative_to(q.resolve())),None)
setup={'name':args.name or args.input.stem,'isModule':rootmod,'importArts':out,'dynlibs':[],'plugins':[],'options':{}}
if args.package or owner:setup['package']=args.package or owner
args.output.write_text(json.dumps(setup,separators=(',',':')))
print(f'{args.output}: {len(out)} explicit import artifact sets; {sum(s[0] for s in states.values())} full',flush=True)

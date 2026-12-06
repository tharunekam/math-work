"""Verify the exact cyclic weights separately in every frozen source family, resumably."""
from pathlib import Path
import hashlib,json,re,subprocess,time,zipfile
here=Path(__file__).resolve().parent
original=here.parent/'cutoff139.zip';sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(original.read_bytes())=='11160256b3a2ec7e97d17711864e4cff651c74650a5372dc676667bf21dfa2f2'
cpp=here/'differential.cpp';binary=here/'differential-check';check=sha(cpp.read_bytes())
path=here/'numeric-progress.json';progress=json.loads(path.read_bytes()) if path.exists() else {}
if not binary.exists() or not (here/'numeric-build.json').exists() or json.loads((here/'numeric-build.json').read_bytes())['source']!=check:
 cmd=['g++','-O2','-std=c++20','-Wall','-Wextra','-Werror',str(cpp),'-o',str(binary),'-lgmpxx','-lgmp']
 subprocess.run(cmd,check=True)
 (here/'numeric-build.json').write_text(json.dumps({'argv':cmd,'source':check,'binary':sha(binary.read_bytes()),'version':subprocess.check_output(['g++','--version'],text=True).splitlines()[0]},indent=2)+'\n')
compiled=sha(binary.read_bytes())
with zipfile.ZipFile(original) as z:
 modules=[n for n in z.namelist() if re.fullmatch(r'sources/Kernel139P\d{3}L\d+\.lean',n)]
 group=lambda n:re.fullmatch(r'sources/Kernel139P(\d{3})L\d+\.lean',n)[1]
 for family in sorted({group(n) for n in modules}):
  items=[n for n in modules if group(n)==family]
  h=hashlib.sha256()
  for n in sorted(items):h.update(z.read(n))
  if family in progress and progress[family]['ordered_sources_sha256']==h.hexdigest() and progress[family]['program']==compiled:continue
  data=bytearray();leaves=0;started=time.monotonic()
  for n in sorted(items):
   for m in re.finditer(rb'private def (\w+)_phase : Profile := \[([^\n]*)\]\nprivate def \1_sites : Profile := \[([^\n]*)\]\nprivate def \1_caps : Profile := \[([^\n]*)\]',z.read(n)):
    profiles=[re.findall(rb'\((\d+),(\d+)\)',v) for v in [m[2],m[3],m[4]]]
    row=[str(len(ps)).encode() for ps in profiles]
    row.extend(a for ps in profiles for pair in ps for a in pair)
    data.extend(b' '.join(row)+b'\n');leaves+=1
  result=subprocess.run([str(binary)],input=data,capture_output=True,check=True)
  parsed=list(map(int,result.stdout.split()))
  assert len(parsed)==4 and parsed[0]==leaves and not result.stderr
  curr={'ordered_sources_sha256':h.hexdigest(),'program':compiled,'leaf_modules':len(items),'leaves':leaves,'histograms':parsed[1],'digits':parsed[2],'max_radix_bits':parsed[3],'seconds':round(time.monotonic()-started,3)}
  progress[family]=curr;tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(progress,indent=2)+'\n');tmp.replace(path);print(family,leaves,parsed[1:3],flush=True)
 whole={'families':len(progress),'leaves':sum(x['leaves'] for x in progress.values()),'histograms':sum(x['histograms'] for x in progress.values()),'digits':sum(x['digits'] for x in progress.values()),'original':sha(original.read_bytes()),'program':compiled,'scope':'Exact integer comparisons; the pinned Lean kernel composition is recorded separately.'}
 assert whole['leaves']==16502 and sum(x['leaf_modules'] for x in progress.values())==1384
 (here/'numeric-complete.json').write_text(json.dumps(whole,indent=2)+'\n');print(whole)

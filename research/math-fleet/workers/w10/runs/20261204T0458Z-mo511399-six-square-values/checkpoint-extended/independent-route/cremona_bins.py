"""Read individually pinned ecdata blobs in a temporary Git object directory, preserving compact per-bin outputs."""
import json,os,subprocess,sys,tempfile,time
from pathlib import Path
from cremona_pilot import emit as emit_points
from cremona_generators import emit as emit_generators
ROOT=Path(__file__).resolve().parent
repo=ROOT/'ecdata-catalog';commit='6fedd3ab463a70e52061ebc0b04832ad19fd2e01';start=int(sys.argv[1]);stop=int(sys.argv[2]);minimum=int(sys.argv[3]);mode=sys.argv[4]
table=sys.argv[5] if len(sys.argv)>5 else 'intpts';emit=emit_generators if table=='allgens' else emit_points
rows=subprocess.check_output(['git','-C',str(repo),'ls-tree',commit+':'+table],text=True).splitlines()
manifest={}
for row in rows:
  mode0,typ,sha,file=row.split();base=int(file.split('.')[-1].split('-')[0]);manifest[base]=(file,sha)
out=ROOT/'cremona-bins';out.mkdir(exist_ok=True)
for base,(file,sha) in sorted(manifest.items()):
 if not start<=base<stop:continue
 result=out/f'{file}-{mode}{minimum}.json'
 if result.exists():continue
 with tempfile.TemporaryDirectory(prefix='ecdata-blob-',dir=ROOT) as scratch:
  env={**os.environ,'GIT_OBJECT_DIRECTORY':scratch,'GIT_ALTERNATE_OBJECT_DIRECTORIES':str(repo/'.git/objects'),'GIT_TERMINAL_PROMPT':'0'}
  proc=subprocess.Popen(['git','-C',str(repo),'cat-file','blob',sha],env=env,stdout=subprocess.PIPE)
  t=time.monotonic()
  try:emit(proc.stdout,result,mode,minimum)
  finally:proc.stdout.close()
  if proc.wait()!=0:
   result.unlink(missing_ok=True);raise RuntimeError('Git read failed for '+sha)
  j=json.loads(result.read_text());j.update(file=table+'/'+file,git_blob=sha,elapsed_s=round(time.monotonic()-t,3));result.write_text(json.dumps(j,indent=2)+'\n');print(file,sha,len(j['found']),flush=True)

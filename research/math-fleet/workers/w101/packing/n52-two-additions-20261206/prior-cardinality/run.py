import subprocess,concurrent.futures,pathlib,sys
p=pathlib.Path('logs');p.mkdir(exist_ok=True)
N=int(sys.argv[1]);K=int(sys.argv[2]); start=int(sys.argv[3]) if len(sys.argv)>3 else 0
def run(i):
 b=p/str(i)
 with b.with_suffix('.log').open('w') as o,b.with_suffix('.err').open('w') as e:
  try:r=subprocess.run(['./driver',str(i),str(K)],stdout=o,stderr=e,timeout=10).returncode
  except subprocess.TimeoutExpired:r=124
 b.with_suffix('.exit').write_text(str(r)+'\n')
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(run,range(start,N)))

from concurrent.futures import ThreadPoolExecutor
import subprocess,pathlib

def run(i):
 p=pathlib.Path('logs')/str(i)
 with open(str(p)+'.log','w') as o,open(str(p)+'.err','w') as e:
  try:r=subprocess.run(['./driver',str(i),'2000'],stdout=o,stderr=e,timeout=90).returncode
  except subprocess.TimeoutExpired:r=124
 pathlib.Path(str(p)+'.exit').write_text(str(r)+'\n')
with ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(run,range(512)))

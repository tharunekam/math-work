from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess
D=Path('deferred');R=Path('replay_logs');R.mkdir(exist_ok=True)
def run(p):
 q=R/p.stem
 with open(str(q)+'.log','w') as o,open(str(q)+'.err','w') as e:
  try:r=subprocess.run(['./replay',str(p),'20000'],stdout=o,stderr=e,timeout=25).returncode
  except subprocess.TimeoutExpired:r=124
 Path(str(q)+'.exit').write_text(str(r)+'\n')
with ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(run,sorted(D.glob('*.txt'))))

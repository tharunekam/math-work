"""Run finite endpoint domains; keep compressed-domain filters and row IDs explicit in filenames."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import json,subprocess
p=Path(__file__).resolve().parent; out=p/'endpoints';out.mkdir(exist_ok=True)
jobs=[(9,i,'mixed',-1) for i in (0,1,2)]+[(j,i,'all',-1) for i in (0,1) for j in (0,4,5,7)]+[(9,3,'mixed',h) for h in range(66)]
inputs={row:subprocess.check_output(['python3',str(p/'row_input.py'),str(row)]) for row,_,_,_ in jobs}
def execute(task):
 row,k,mode,h=task
 data=subprocess.check_output([str(p/'endpoint_moments'),str(k),str(h),mode],input=inputs[row]);summary=json.loads(data.splitlines()[-1]);assert summary['kind']=='summary'
 (out/f'row{row}-{k}release-{mode}-{h}.jsonl').write_bytes(data)
 return task,summary
with ThreadPoolExecutor(max_workers=3) as pool:
 tasks=[pool.submit(execute,j) for j in jobs]
 for future in as_completed(tasks):
  j,v=future.result();print(*j,v['scopes'],v['moments_0_1_2_by_endpoints'],flush=True)

import json,os,urllib.request
from pathlib import Path
states=[]; ok=True
for run in [47882764852,47901712245,47938261182,47949428525]:
    try:
        req=urllib.request.Request(f'https://api.github.com/repos/tharunekam/math-work/actions/runs/{run}/jobs',headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','User-Agent':'exact-native-receipt'})
        with urllib.request.urlopen(req,timeout=15) as response: jobs=json.load(response)['jobs']
        states.append({'run':run,'jobs':[{k:j.get(k) for k in ['id','status','conclusion','runner_id']} for j in jobs]})
        ok=ok and len(jobs)==1 and jobs[0]['status']=='queued' and not jobs[0].get('runner_id')
    except Exception as exc:
        states.append({'run':run,'read_error':type(exc).__name__});ok=False
Path('results/existing-stock-jobs.json').write_text(json.dumps(states,indent=2)+'\n')
with open(os.environ['GITHUB_OUTPUT'],'a') as output:output.write('stock='+str(ok).lower()+'\n')

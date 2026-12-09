import subprocess,time,json
from pathlib import Path
rows=[]
for i in [3310,3313,3317,3329,3333,3335]:
    row={'domain':i}
    for exe in ['mixed23','coupled']:
        t=time.monotonic(); p=subprocess.run(['./'+exe,str(i),'5000'],capture_output=True,text=True,timeout=120); elapsed=time.monotonic()-t
        Path(f'{i}-{exe}-current.log').write_text(p.stdout);Path(f'{i}-{exe}-current.err').write_text(p.stderr)
        assert p.returncode==0
        fields={k:int(v) for k,v in [s.split('=') for s in p.stdout.strip().split()[1:]]}; assert fields['unknown']==fields['solved']==0 and fields['tried']==fields['linebad']+fields['failed']
        row[exe]={'seconds':elapsed,'exit':p.returncode,'fields':fields,'stderr':p.stderr}
    assert row['mixed23']['fields']['tried']==row['coupled']['fields']['tried']
    rows.append(row);Path('coupled-bench.json').write_text(json.dumps(rows,indent=2)+'\n');print(i,row,flush=True)

import json,re,subprocess,time,pathlib
rows=[]
for i in [3310,3313,3317,3329,3333,3335]:
 row={'domain':i}
 for exe in ['fused','component']:
  t=time.monotonic();r=subprocess.run(['./'+exe,str(i),'5000'],capture_output=True,text=True,timeout=150);dt=time.monotonic()-t
  for ext,v in [('log',r.stdout),('err',r.stderr),('exit',str(r.returncode)+'\n')]:pathlib.Path(f'{i}.{exe}.new.{ext}').write_text(v)
  assert r.returncode==0
  c={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',r.stdout)}
  assert c['idx']==i and c['tried']==c['linebad']+c['pass'] and c['pass']==c['failed'] and c['unknown']==c['solved']==0
  row[exe]={'counts':c,'seconds':dt,'diagnostics':r.stderr.strip()}
 assert row['fused']['counts']==next(x['fused']['counts'] for x in json.load(open('fused-receipt.json')) if x['domain']==i)
 assert row['component']['counts']['tried']==row['fused']['counts']['tried']
 rows.append(row);pathlib.Path('component-receipt.json').write_text(json.dumps(rows,indent=2)+'\n');print(row,flush=True)

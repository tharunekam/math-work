import re, subprocess, pathlib, json, time
p=pathlib.Path('.')
ids=[3310,3313,3317,3329,3333,3335]
rows=[]
for i in ids:
    def run(kind, exe):
        t=time.monotonic(); r=subprocess.run([exe,str(i),'5000'],capture_output=True,text=True,timeout=150); dt=time.monotonic()-t
        (p/f'{i}.{kind}.fresh.log').write_text(r.stdout); (p/f'{i}.{kind}.fresh.err').write_text(r.stderr); (p/f'{i}.{kind}.fresh.exit').write_text(str(r.returncode)+'\n')
        assert r.returncode==0
        x={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',r.stdout)}
        assert x['idx']==i and x['tried']==x['linebad']+x['pass'] and x['pass']==x['failed'] and x['unknown']==x['solved']==0
        return {'counts':x,'seconds':dt,'stderr':r.stderr}
    a=run('disjoint','./disjoint');b=run('orientation','./orientation');assert a['counts']['tried']==b['counts']['tried']
    old={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',(p/f'{i}.disjoint.log').read_text())};assert old==a['counts']
    rows.append({'domain':i,'baseline':a,'candidate':b});(p/'orientation-receipt.json').write_text(json.dumps(rows,indent=2)+'\n')
    print(i,a,b,flush=True)

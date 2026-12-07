import subprocess,concurrent.futures,pathlib,re,shutil
p=pathlib.Path('logs'); old=pathlib.Path('interrupted');old.mkdir(exist_ok=True)
missing=[]
for i in range(1623):
 b=p/str(i)
 if b.with_suffix('.exit').exists() and b.with_suffix('.exit').read_text().strip()=='0' and 'FINAL' in b.with_suffix('.log').read_text():continue
 missing.append(i)
 for f in p.glob(f'{i}.*'):shutil.move(f,old/f.name)
def run(i):
 b=p/str(i)
 with b.with_suffix('.log').open('w') as o,b.with_suffix('.err').open('w') as e:
  try:r=subprocess.run(['./driver',str(i),'300'],stdout=o,stderr=e,timeout=25).returncode
  except subprocess.TimeoutExpired:r=124
 b.with_suffix('.exit').write_text(str(r)+'\n')
print('Missing:',missing,flush=True)
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as ex:list(ex.map(run,missing))

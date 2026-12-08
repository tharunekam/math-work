from pathlib import Path
import json,subprocess,sys
sets=[('end',1),('end',2),('end',3),('end',4),('end',5),('mixed',2),('mixed',3),('mixed',12)]
def run(worker,total):
 tasks=[]
 for type_,i in sets:
  path=Path(f'sections-{type_}-{i}.json');n=len(json.loads(path.read_text())['leaves'])
  tasks += [(type_,i,j) for j in range(0,n,40)]
 for t in range(worker,len(tasks),total):
  typ,i,j=tasks[t];p=Path(f'deep-{typ}-{i:02d}-{j:05d}.json')
  if p.exists() and p.stat().st_size:continue
  with p.open('w') as out:subprocess.run(['node','--max-old-space-size=110','manifest.js','check',typ,str(i),str(j),str(j+40)],stdout=out,check=True)
  r=json.loads(p.read_text()); print(typ,i,j,r['st']['vertices'],len(r['hits']),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:3]))


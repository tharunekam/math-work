from pathlib import Path
import subprocess,json
for family,labels in [('end',[6,7,8,9,11,12,13,14,33]),('mixed',[1,4,7,9,10,11,14,22,25,26,27,28])]:
 for label in labels:
  start=0; total=1
  while start<total:
   file=Path(f'high-{family}-{label:02d}-{start:04d}.json')
   if not file.exists() or not file.stat().st_size:
    with file.open('w') as out:
     subprocess.run(['node','--max-old-space-size=130','high-sections.js',family,str(label),str(start),str(start+25)],stdout=out,check=True)
   row=json.loads(file.read_text());total=row['leaves'];start+=25
  print(family,label,total,flush=True)


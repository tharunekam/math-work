from pathlib import Path
import json, subprocess
sizes={1:946,2:354,3:283,4:805,5:268,6:833,7:335,9:671,10:255,13:753,14:665}
for index in [3,10,14,2,5,7,1,4,6,9,13]:
 for a in range(0,sizes[index],100):
  p=Path('exception-%02d-%04d.json'%(index,a))
  if p.exists() and p.stat().st_size:continue
  with p.open('w') as f:subprocess.run(['node','--max-old-space-size=280','exceptional-replay.js',str(index),str(a),str(a+100)],check=True,stdout=f)
  row=json.loads(p.read_text())
  print(index,a,row['st']['charts'],len(row['rest']['hits']),len(row['rest']['lines']),flush=True)

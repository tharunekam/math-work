from intervals import run
from pathlib import Path
import json
D=Path(__file__).resolve().parent
lo=250
seed=[lo+x for x in (96,83,64,0,25,38,39,4)]
for width in [269,256]:
 run([(lo,lo+width-1)],seeds=seed,group='verified')
 if json.loads((D/'verified'/(f'{lo}-{lo+width-1}.json')).read_bytes())['exit']==20:break

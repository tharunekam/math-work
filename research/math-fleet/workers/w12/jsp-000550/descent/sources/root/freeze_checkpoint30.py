from pathlib import Path
import json
r=Path(__file__).resolve().parent;d='search2/length7-bad-elliptic'
v={'seventeen-elliptic-specializations':dict(cwd=d,target='component.json',command=['@PYTHON','component.py'],manifests=[[d+'/ELLIPTIC_SHA256SUMS',d]],extra=[])}
(r/'checkpoint30-tasks.json').write_text(json.dumps(v,indent=2)+'\n')

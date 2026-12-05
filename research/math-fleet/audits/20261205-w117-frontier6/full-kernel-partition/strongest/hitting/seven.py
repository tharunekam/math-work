"""Check each native full-geometry seven-red artifact independently on precisely the AP geometry."""
from pathlib import Path
import json
from intervals import run
D=Path(__file__).resolve().parent
for v in json.loads((D.parent/'small-cap100k.json').read_bytes()):
 if v['verified']:
  run([(1,278)],v['guard'],'seven-'+v['file'].split('-')[1].split('.')[0])

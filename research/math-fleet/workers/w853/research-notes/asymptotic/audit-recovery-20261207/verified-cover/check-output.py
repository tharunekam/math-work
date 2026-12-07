"""Translate each true medium entry result and check the complete real rectangle cover independently."""
import json,sys,subprocess,tempfile
from pathlib import Path
p=Path(sys.argv[1]);n=int(sys.argv[2]);base=Path(__file__).resolve().parent
r=json.loads(p.read_bytes());assert r['orders'][0]==n
stream=[]
for i,s in enumerate(r['shelves']):
    stream.append({'N':n,'U':r['orders'][1],'index':i,'domain':s['energy'],'prices':s['prices']})
    for b in s['rectangles']:
        stream.append({**b,'priceMillionths':b['rawGainMillionths'],'lowerNumerator':b['lower'][0],'lowerDenominator':b['lower'][1]})
    stream.append({'completedShelf':i,'energy':s['energy']})
with tempfile.TemporaryDirectory() as tmp:
    out=Path(tmp)/'cells.jsonl';out.write_text(''.join(json.dumps(v,separators=(',',':'))+'\n' for v in stream))
    subprocess.run([sys.executable,'-I',str(base/'validate-cover.py'),str(out),str(n)],check=True)

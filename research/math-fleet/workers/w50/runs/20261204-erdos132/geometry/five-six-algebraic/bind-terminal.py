import hashlib,json,sys
from pathlib import Path
P=Path(__file__).parent;m,a,b=map(int,sys.argv[1:]);z=[]
for i in range(a,b):
    f=P/('terminal-first-%d'%m)/('row-%03d.json'%i);s=f.read_bytes();v=json.loads(s)
    o={'i':i,'blob':hashlib.sha1(b'blob '+str(len(s)).encode()+b'\x00'+s).hexdigest(),'result':v};z.append(o)
out=P/('first-terminal-%d-%03d-%03d.json'%(m,a,b));out.write_text(json.dumps(z,separators=(',',':'))+'\n');print(m,a,b,sum(r['result']['unresolved'] for r in z),out.stat().st_size)

import hashlib,json,sys
from pathlib import Path
p=Path(__file__).parent;m=int(sys.argv[1]);begin=int(sys.argv[2]);end=int(sys.argv[3]);prefix=p/('components-%d'%m)
data=[]
for i in range(begin,end):
    f=prefix/('sector-%04d.json'%i);r=json.loads(f.read_text());raw=f.read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()
    data.append({'index':i,'blob':blob,'row':r})
dest=p/('supports-%d-%04d-%04d.json'%(m,begin,end));dest.write_text(json.dumps(data,separators=(',',':'))+'\n')
print(m,begin,end,sum(len(r['row']['support']) for r in data))

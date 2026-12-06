"""Copy the exact authenticated checker archives to the durable branch through content-addressed chunks."""
import base64,hashlib,io,json,os,urllib.request,zipfile
from pathlib import Path
spec=[{"id":15981576585,"sha":"87ace47be121a1ca5258c8be7d9fd6f2b92e00d07d5ac936d8feb674855233b5","bytes":616410}]
for row in spec:
    url='https://api.github.com/repos/'+os.environ['GITHUB_REPOSITORY']+'/actions/artifacts/'+str(row['id'])+'/zip'
    req=urllib.request.Request(url,headers={'Accept':'application/vnd.github+json','User-Agent':'green17-original-signed'})
    req.add_unredirected_header('Authorization','Bearer '+os.environ['GH_TOKEN'])
    with urllib.request.urlopen(req,timeout=180) as f:data=f.read()
    assert len(data)==row['bytes'] and hashlib.sha256(data).hexdigest()==row['sha']
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        assert z.testzip() is None
        if row['id']==15973508273:
            for name in ('CornerTree.log','semantic-sha256.txt'):
                txt=z.read(name).decode()
                print('PREVIOUS',name,[s for s in txt.splitlines() if 'corner_' in s or 'CornerTree' in s],flush=True)
    for start in range(0,len(data),3072):
        print('SIGNEDW117',row['id'],start,base64.b64encode(data[start:start+3072]).decode(),flush=True)

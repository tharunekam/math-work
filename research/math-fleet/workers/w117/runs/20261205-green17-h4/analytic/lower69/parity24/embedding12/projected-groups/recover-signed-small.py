"""Copy the exact authenticated checker archives to the durable branch through content-addressed chunks."""
import base64,hashlib,io,json,os,urllib.request,zipfile
from pathlib import Path
spec=json.loads("[{\"id\":15977014850,\"sha\":\"eb4e55a4dbce106eecf46da887c9e735c088ba74800e5172c174f897872ceead\",\"bytes\":107205},{\"id\":15973508273,\"sha\":\"854b112dbcdb780ef05712cdf904d6c0cbc0303a2e1b33537a8a1d15c48e4a69\",\"bytes\":5403},{\"id\":15971266857,\"sha\":\"b233a80aee18e4976f22c2170da1ac0467b72247f787bcb6485f4eba8ad4b616\",\"bytes\":374732}]")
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

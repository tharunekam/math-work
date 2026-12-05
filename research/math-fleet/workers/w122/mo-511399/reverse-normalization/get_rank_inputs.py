"""Extract the ten ICARM Watkins rank-seven congruent-number models and verify every witness."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from math import isqrt
from pathlib import Path
import hashlib,json,re,sys,urllib.request

base='https://elliptic-rank.icarm.cloud'
listing=base+'/curves?family=congruent&minrank=7&rankmode=eq'
def read(url):
    request=urllib.request.Request(url,headers={'User-Agent':'mathematical-witness-replay'})
    with urllib.request.urlopen(request,timeout=25) as result:return result.read()
def model(i):
    url=base+'/curve/'+str(i)+'.json';raw=read(url);data=json.loads(raw);a1,A,a3,B,C=map(int,data['ainvs']);assert a1==a3==A==C==0 and B<0
    n=isqrt(-B);assert n*n==-B and data['torsion']==[2,2] and len(data['points'])>=7
    for X,Y in data['points']:
        x,y=Fraction(X),Fraction(Y);assert y*y==x*(x-n)*(x+n)
    return {'source':url,'sha256':hashlib.sha256(raw).hexdigest(),'id':'icarm-'+str(i),'roots':[-n,0,n],'points':data['points']}
if __name__=='__main__':
    ids=sorted({int(i) for i in re.findall(rb'/curve/(\d+)(?:"|\')',read(listing))});assert len(ids)==10
    with ThreadPoolExecutor(max_workers=3) as pool:models=list(pool.map(model,ids))
    Path(sys.argv[1]).write_text(json.dumps(models,sort_keys=True,indent=2)+'\n');print('source models',len(models),'points',sum(len(m['points']) for m in models))

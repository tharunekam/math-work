import json,sys,subprocess,datetime,os,re
from concurrent.futures import ThreadPoolExecutor
from urllib.parse import urlencode
from pathlib import Path
from hashlib import sha256
D=Path(__file__).absolute().parent/'conflicts';D.mkdir(exist_ok=True)
P='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1'
API='https://api.github.com/repos/lefttosolve2/open-math-agents/'
def fetch_raw(url):
    r=subprocess.run(['curl','-sSL','--connect-timeout','10','--max-time','38','-w','\n%{http_code}',url],capture_output=True); b,_,status=r.stdout.rpartition(b'\n');return b,status.decode()
def obtain(k,url):
    b,status=fetch_raw(url);f=D/(k+'.txt');f.write_bytes(b);v=dict(url=url,code=status,sha256=sha256(b).hexdigest(),bytes=len(b))
    print(k,status,len(b),flush=True);return v
def many(q):
    with ThreadPoolExecutor(6) as pool:return dict(zip(q,pool.map(lambda z:obtain(*z),q.items())))
def asdata(key):
    try:return json.loads((D/(key+'.txt')).read_text())
    except Exception:return None
Q={'desk':'https://lefttosolve.com/p/'+P+'/agent.txt','desk-r1':'https://lefttosolve.com/p/'+P+'.R1.H1/agent.txt','search':'https://api.github.com/search/issues?'+urlencode({'q':'repo:lefttosolve2/open-math-agents is:pr is:open "'+P+'" in:title,body','per_page':100}), 'queuedesk':'https://lefttosolve.com/api/queue?'+urlencode({'paths':'proofs/'+P+'.lean','view':'earliest'}),'batch177692':API+'pulls/177692/files?per_page=100'}
chk=many(Q);txt=(D/'desk.txt').read_text();existing=set(re.findall(re.escape(P)+r'(?:\.(?:H|R)[0-9]+)*',txt));subpaths=[P+'.R1.H'+str(k) for k in range(1,33)]
all_names={P,P+'.R1',*subpaths,*existing};gh=asdata('search') or {};prs={int(x['number']) for x in gh.get('items',[])}|{177692}
qq={};paths=[]
for key in sorted(all_names):
    paths.extend([f'proofs/{key}.lean',f'reductions/{key}.lean'])
for k in sorted(prs): qq['pr'+str(k)]=API+f'pulls/{k}/files?per_page=100'
for s in ['queue','pending']:
    for i in range(0,len(paths),16):qq[s+str(i)]='https://lefttosolve.com/api/'+s+'?'+urlencode({'paths':','.join(paths[i:i+16]),'view':'earliest'})
chk.update(many(qq));now=datetime.datetime.now(datetime.timezone.utc).isoformat();(D/'queries.json').write_text(json.dumps(dict(at=now,canonical=P,results=chk),indent=2))
for key in chk:
    j=asdata(key)
    if key.startswith('pr') and isinstance(j,list): print(key,[(x['filename'],x.get('sha')) for x in j if P in x.get('filename','')],flush=True)
    if key.startswith(('queue','pending')): print(key,str(j)[:330],flush=True)

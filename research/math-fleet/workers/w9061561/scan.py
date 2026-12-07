"""Audit a closed interval of triangular indices with two pinned, independent integer scanners."""
import argparse,concurrent.futures,datetime,hashlib,json,math,os,platform,subprocess,time
from pathlib import Path

ROOT=Path(__file__).resolve().parent
WIDE="e850e738529529fe852b53b7cd1edf9939859caf"
INDEPENDENT="08d43e06a2f4035c4171f4b2cded3b249ee239bb"
FIRST=529150262213
STOP=(math.isqrt(8*(10**24-1)+1)-1)//2
assert STOP==1414213562372 and STOP*(STOP+1)//2<10**24<=(STOP+1)*(STOP+2)//2

def blob(raw):
    return hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()

def build(work, stop=STOP):
    work.mkdir(parents=True,exist_ok=True)
    specs=[('wide','wide.cpp',WIDE,'stop>1000000000000ULL',f'stop>{stop}ULL'),
           ('independent','independent.cc',INDEPENDENT,'hi>36000000001ULL',f'hi>{stop+1}ULL')]
    pins={}
    for name,path,h,old,new in specs:
        raw=(ROOT/'scanners'/path).read_bytes()
        assert blob(raw)==h
        src=raw.decode();assert src.count(old)==1
        source=src.replace(old,new).encode()
        cpp=work/path;cpp.write_bytes(source)
        command=['c++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(cpp),'-o',str(work/name)]
        subprocess.run(command,check=True)
        pins[name]={'source_git_blob':h,'extended_source_sha256':hashlib.sha256(source).hexdigest(),'compiler_command':command}
    return pins

def digest_lines(s):
    return hashlib.sha256(s.encode()).hexdigest()

def witness(n):
    m=n*(n+1)//2;s=str(m)
    d=int(''.join(str(abs(int(a)-int(b))) for a,b in zip(s,s[1:])) or '0')
    root=math.isqrt(8*d+1)
    if root*root!=8*d+1:return None
    return [n,m,(root-1)//2,d]

def scan(work,lo,hi):
    def run(name):
        command=[str(work/name),str(lo),str(hi+(name=='independent'))]
        start=time.monotonic(); p=subprocess.run(command,check=True,text=True,capture_output=True)
        assert not p.stderr
        rows=[list(map(int,l.split())) for l in p.stdout.splitlines()]
        return rows,{'command':command,'seconds':round(time.monotonic()-start,4),'stdout_sha256':digest_lines(p.stdout),'exit':p.returncode}
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:
        (w,wr),(b,br)=pool.map(run,['wide','independent'])
    assert all(len(x)==4 for x in w) and all(len(x)==2 for x in b)
    assert [[n,j] for n,m,j,d in w]==b
    assert sorted({r[0] for r in w})==[r[0] for r in w]
    assert all(lo<=r[0]<=hi and witness(r[0])==r for r in w)
    return {'lo':lo,'hi':hi,'indices':hi-lo+1,'hits':w,'wide':wr,'independent':br}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('lo',type=int);parser.add_argument('hi',type=int)
    parser.add_argument('work',type=Path);parser.add_argument('receipt',type=Path)
    parser.add_argument('--chunk',type=int,default=250000000)
    a=parser.parse_args()
    assert FIRST<=a.lo<=a.hi<=STOP and 0<a.chunk<=1000000000
    pins=build(a.work)
    ctrl=scan(a.work,20000,85000)
    oracle=[v for n in range(20000,85001) if (v:=witness(n)) is not None]
    assert ctrl['hits']==oracle and len(oracle)>0
    high_control=scan(a.work,153373459223,153373459223)
    assert high_control['hits']==[witness(153373459223)] and high_control['hits'][0] is not None
    receipt={'scope':[a.lo,a.hi],'toolchain':subprocess.check_output(['c++','--version'],text=True).splitlines()[0],
             'host_architecture':platform.machine(),'pins':pins,'low_control_hits':len(oracle),
             'high_control':high_control['hits'],'source_commit':os.environ.get('GITHUB_SHA'),
             'checked':[],'started':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'running'}
    def save():
        out=a.receipt.with_suffix('.tmp');out.write_text(json.dumps(receipt,indent=2)+'\n');out.replace(a.receipt)
    save()
    for lo in range(a.lo,a.hi+1,a.chunk):
        chunk=scan(a.work,lo,min(a.hi,lo+a.chunk-1));receipt['checked'].append(chunk);save()
        print(chunk['lo'],chunk['hi'],chunk['hits'],flush=True)
    assert sum(r['indices'] for r in receipt['checked'])==a.hi-a.lo+1
    receipt['status']='passed';receipt['completed']=datetime.datetime.now(datetime.timezone.utc).isoformat();save()
if __name__=='__main__':main()

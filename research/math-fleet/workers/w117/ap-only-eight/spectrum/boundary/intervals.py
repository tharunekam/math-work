"""Generate and independently consume native W02 AP-ordinal trees for the new eight-red pattern."""
from pathlib import Path
import json,struct,subprocess,hashlib,tempfile,gzip,time,resource,sys
D=Path(__file__).resolve().parent;sha=lambda b:hashlib.sha256(b).hexdigest()
seeds=[202,240,217,234,276,260,253,211]
def replay(raw,original,n):
    words=[v[0] for v in struct.iter_unpack('<H',raw)];edges=[tuple(a+k*d for k in range(17)) for d in range(1,(n-1)//16+1) for a in range(n-16*d)];masks=[sum(1<<k for k in e) for e in edges];cursor=branches=forced=conflicts=deep=0
    def add(rs,blue,x):
        assert not (blue>>x)&1
        for y in rs:
            a,b=sorted((x,y));assert a<b;d=b-a
            if a>=d:blue|=1<<(a-d)
            if b+d<n:blue|=1<<(b+d)
            if d%2==0:blue|=1<<(a+d//2)
        return (x,)+rs,blue
    def walk(rs,rm,bs,depth):
        nonlocal cursor,branches,forced,conflicts,deep
        idx=words[cursor]-1;cursor+=1;assert 0<=idx<len(edges) and rm&masks[idx]==0;cnt=0
        for x in edges[idx]:
            if bs>>x&1:continue
            nxt,bb=add(rs,bs,x);walk(nxt,rm|(1<<x),bb,depth+1);bs|=1<<x;cnt+=1
        deep=max(deep,depth)
        if cnt==0:conflicts+=1
        elif cnt==1:forced+=1
        else:branches+=1
    rs=();bs=0
    for x in original:rs,bs=add(rs,bs,x)
    walk(rs,sum(1<<v for v in rs),bs,0);assert cursor==len(words)
    return dict(nodes=cursor,conflicts=conflicts,branch_nodes=branches,forced_nodes=forced,depth=deep)
def no_core():resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def run(cases, seeds=seeds, group='outputs'):
    assert subprocess.check_output(['git','hash-object',str(D/'hitting.cpp')],text=True).strip()=='a18ccffcfde901f82e1cb84aeba3ce9dbfadaf74'
    assert subprocess.check_output(['git','hash-object',str(D/'make_tree.py')],text=True).strip()=='33e64fc74542c097728ce23fc26ada4007bee613'
    with tempfile.TemporaryDirectory() as temp:
      t=Path(temp);(t/'hitting.cpp').write_bytes((D/'hitting.cpp').read_bytes());subprocess.run(['python',str(D/'make_tree.py')],cwd=t,check=True)
      cpp=t/'hitting_tree.cpp';source=cpp.read_text().replace('proof_words>250000','proof_words>4500000').replace('if(edge<0)throw std::logic_error("satisfying branch cannot yield refutation");','if(edge<0)return;');cpp.write_text(source);exe=t/'hit'
      subprocess.run(['g++','-O3','-std=c++20',str(cpp),'-o',str(exe)],check=True)
      metadir=D/group;metadir.mkdir(exist_ok=True)
      for lo,hi in cases:
        tag=f'{lo}-{hi}';meta=metadir/(tag+'.json')
        if meta.is_file() and json.loads(meta.read_bytes()).get('exit') in (10,20):continue
        n=hi-lo+1;seed=[v-lo for v in seeds];assert min(seed)>=0 and max(seed)<n
        edges=[tuple(-(a+k*d) for k in range(3)) for d in range(1,(n-1)//2+1) for a in range(1,n-2*d+1)]+[tuple(a+k*d for k in range(17)) for d in range(1,(n-1)//16+1) for a in range(1,n-16*d+1)]
        formula=('p cnf '+str(n)+' '+str(len(edges))+'\n'+''.join(' '.join(map(str,(*r,0)))+'\n' for r in edges)).encode();(t/'formula.cnf').write_bytes(formula);(t/'cube').write_text(' '.join(str(x+1) for x in seed)+'\n');start=time.monotonic()
        res=subprocess.run([str(exe),'formula.cnf','180','cube','cube'],cwd=t,text=True,capture_output=True,preexec_fn=no_core)
        desc=dict(lo=lo,hi=hi,n=n,seed_0based=seed,dimacs_sha256=sha(formula),native_source_sha256=sha(source.encode()),exit=res.returncode,stdout=res.stdout[-900:],stderr=res.stderr[-440:],seconds=round(time.monotonic()-start,3))
        if res.returncode==10:
         line=next(l for l in res.stdout.splitlines() if l.startswith('model red'));truth=set(map(int,line.split()[2:]));assert all(x+1 in truth for x in seed)
         assert all(any((abs(l) in truth)==(l>0) for l in r) for r in edges)
         desc['satisfying_red_one_based']=sorted(truth);desc['sat_checked_clauses']=len(edges)
        if res.returncode==20:
         raw=(t/'hitting-certificate.bin').read_bytes();desc['verified']=replay(raw,seed,n)
         gz=gzip.compress(raw,6,mtime=0);(metadir/(tag+'.u16.gz')).write_bytes(gz)
         desc.update(raw_sha256=sha(raw),raw_bytes=len(raw),gzip_sha256=sha(gz))
        meta.write_text(json.dumps(desc,indent=2)+'\n');print(tag,res.returncode,desc.get('verified'),flush=True)
if __name__=='__main__':run([tuple(map(int,x.split('-'))) for x in sys.argv[1:]])

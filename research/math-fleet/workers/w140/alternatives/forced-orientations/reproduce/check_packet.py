"""Reconstruct each original proof from its actual Lean bytes, run C, and lint all four target paths."""
from pathlib import Path
from hashlib import sha256
import gzip,os,json,re,tempfile,subprocess,sys
from packet import RID,PARENT,here,registry,geometric_cnf
from decode_rows import decode
p=here/'packet-420-451'
vs,orig=geometric_cnf.instance()
ids={256*a+16*b+c+4096*(k=='auxiliary'):i for i,(k,a,b,c) in enumerate(vs,1)}
cases=[([-420],'-420-s19'),([420,-451],'given420_-451-s19'),([420,451],'given420_451-s19')]
with tempfile.TemporaryDirectory(dir=here) as td:
    temp=Path(td)
    for sub in ('proofs','reductions','data','tools'):(temp/sub).mkdir()
    (temp/'tools/lint.py').symlink_to(registry/'tools/lint.py')
    (temp/'data/catalog.json').symlink_to(registry/'data/catalog.json')
    (temp/'reductions'/(RID.rsplit('.H1.R1',1)[0]+'.lean')).symlink_to(PARENT)
    files=[s for d in ['proofs','reductions'] for s in sorted((p/d).glob('*.lean'))]
    for s in files:(temp/s.relative_to(p)).symlink_to(s)
    proofs=[]
    for s in files:
        rel=str(s.relative_to(p))
        lint=subprocess.run([sys.executable,'-I','tools/lint.py',rel,'data/catalog.json'],cwd=temp,capture_output=True,text=True)
        result=json.loads(lint.stdout)
        if lint.returncode or not result.get('ok') or result['errors']:raise ValueError(result)
        expected=RID.rsplit('.H1.R1',1)[0] if rel.startswith('reductions/') else RID
        if result['target']!='OMA.R_'+expected.replace('.','_')+'.'+('H1' if rel.startswith('reductions/') else s.stem.rsplit('.',1)[1]):raise ValueError(result['target'])
        (p/(s.stem+'.lint.json')).write_text(json.dumps(result,indent=2)+'\n')
    for h,(extra,label) in enumerate(cases,1):
        s=(p/'proofs'/(RID+f'.H{h}.lean')).read_text()
        if s.count('theorem OMA.solution : OMA.R_'+RID.replace('.','_')+f'.H{h} :=')!=1:raise ValueError('Incorrect theorem name or type')
        if len(s.encode())>524288:raise ValueError('Proof exceeds cap')
        rows=list(orig)+[(('unit',*vs[abs(v)-1][1:],v>0),(v,)) for v in extra]
        cnf=(f'p cnf {len(vs)} {len(rows)}\n'+''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)).encode()
        raw=gzip.decompress((here/(label+'.lrat.gz')).read_bytes())
        steps=[]
        for ln in raw.splitlines():
            t=list(map(int,ln.split()));z=t.index(0,1);steps.append((t[0],t[1:z],t[z+1:-1]))
        base=sorted({v for _,_,hs in steps for v in hs if v<=len(rows)})
        mapping=base+[i for i,_,_ in steps]
        ls=decode(s,'lit',len(mapping));parents=decode(s,'reason',len(steps))
        physical=[int(x,0) for x in re.search(r'(?m)^def physical : Array Nat := #\[(.*?)\]$',s)[1].split(',')]
        literals=[[ids[physical[v//2]]*(1 if v%2 else -1) for v in row] for row in ls]
        if literals[:len(base)]!=[list(rows[i-1][1]) for i in base]:raise ValueError('Empty or mismatched source input')
        if any(j>=i+len(base) for i,row in enumerate(parents) for j in row):raise ValueError('A forward reference')
        emitted=''.join(' '.join(map(str,[mapping[i+len(base)],*literals[i+len(base)],0,*[mapping[j] for j in hints],0]))+'\n' for i,hints in enumerate(parents)).encode()
        if emitted!=raw:raise ValueError('Re-emitted LRAT differs from original')
        signed=[(int(a),int(b),int(c),v=='true') for a,b,c,v in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',re.search(r'(?m)^def units : List W40Rules.Unit := \[(.*?)\]$',s)[1])]
        if signed!=list(geometric_cnf.FIXED)+[(*vs[abs(v)-1][1:],v>0) for v in extra]:raise ValueError('Incorrect signed context')
        c_path,l_path=temp/'case.cnf',temp/'case.lrat'
        c_path.write_bytes(cnf);l_path.write_bytes(emitted)
        ck=Path(os.environ['W140_CHECKER']);a=subprocess.run([str(ck),str(c_path),str(l_path)],capture_output=True,text=True)
        if a.returncode or 'c VERIFIED' not in a.stdout.splitlines():raise ValueError(a.stderr+a.stdout)
        proofs.append(dict(child=h,source_sha256=sha256(s.encode()).hexdigest(),bytes=len(s.encode()),all_units=signed,
          input_cnf_sha256=sha256(cnf).hexdigest(),lrats_sha256=sha256(emitted).hexdigest(),binding_originals=len(base),
          learned=len(steps),hints=sum(map(len,parents)),checker_exit=a.returncode,checker_stdout=a.stdout,checker_sha256=sha256(ck.read_bytes()).hexdigest()))
        print('H'+str(h),len(s.encode()),len(steps),sum(map(len,parents)),a.returncode,flush=True)
    (p/'semantic-replay.json').write_text(json.dumps(proofs,indent=2)+'\n')

"""Audit both emitted child files against their exact local reduction and reconstitute their positive-hint LRAT."""
from pathlib import Path
from hashlib import sha256
import gzip,json,subprocess,sys,tempfile,re
from render_children import BASE,NS,by_branch,d,root
sys.path.insert(0,str(root/'geometry-h1'))
from geometric_cnf import instance,FIXED

def decode(source,name,n):
    rows=[]
    for m in re.finditer(r'(?m)^def '+name+r'([0-9]+) : Array Nat := #\[(.*)\]$',source):
        if int(m[1])*64!=len(rows):raise ValueError('incorrect table length')
        rows.extend(int(x,0) for x in m[2].split(','))
    if len(rows)!=n:raise ValueError(f'{name}: {len(rows)} versus {n}')
    tab=lambda v:[int(x,0) for x in re.search(r'(?m)^def '+name+v+r' : Array Nat := #\[(.*)\]$',source)[1].split(',')]
    xs,ys=tab('A'),tab('B');g=256
    formula=re.search(r'def '+name+r'Decode.*?if x % 2 = 0 then \(\(p >>> \((\d+) \* \(\(x >>> 1\) % (\d+)\)\)\) % (\d+)\).*?if x % 4 = 1 then \(\(q >>> \(\d+ \* \(\(x >>> 2\) % (\d+)\)',source,re.S)
    if not formula:raise ValueError('unknown proof table expression')
    w,z,cap,y=map(int,formula.groups()); assert cap==1<<w
    out=[]
    for j,v in enumerate(rows):
        a=xs[j//g];c=ys[j//g];row=[]
        while v>1:
            if not v&1:s=(a>>(w*((v>>1)%z)))%cap;v>>=z.bit_length()
            elif v%4==1:s=(c>>(w*((v>>2)%y)))%cap;v>>=1+y.bit_length()
            else:s=(v>>2)%cap;v>>=w+2
            row.append(s)
        if v!=1:raise ValueError('invalid table terminator')
        out.append(row)
    return out

def check(child):
    label,positive=by_branch(child);cert=d/(label+'.lrat.gz');name=BASE+'.'+child+'.lean';src=d/name;source=src.read_text()
    variables,rows=instance();pivot=1+variables.index(('color',5,7,9));rows=rows+[(('unit',5,7,9,positive),(pivot if positive else -pivot,))]
    dimacs='p cnf %d %d\n'%(len(variables),len(rows))+''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)
    raw=gzip.decompress(cert.read_bytes());steps=[]
    for line in raw.decode().splitlines():
        v=list(map(int,line.split()));z=v.index(0,1);steps.append((v[0],v[1:z],v[z+1:-1]))
    base=sorted({j for _,_,q in steps for j in q if j<=len(rows)});ids=base+[i for i,_,_ in steps]
    cs=decode(source,'lit',len(ids));reasons=decode(source,'reason',len(steps))
    physical=[int(x,0) for x in re.search(r'(?m)^def physical : Array Nat := #\[(.*)\]$',source)[1].split(',')]
    bycode={256*a+16*b+c+4096*(kind=='auxiliary'):1+k for k,(kind,a,b,c) in enumerate(variables)}
    literals=[[bycode[physical[v//2]]*(1 if v%2 else -1) for v in row] for row in cs]
    if literals[:len(base)]!=[list(rows[k-1][1]) for k in base]:raise ValueError('base clause mismatch')
    if any(j>=i+len(base) for i,row in enumerate(reasons) for j in row):raise ValueError('forward reference')
    emitted=''.join(' '.join(map(str,[ids[j+len(base)],*literals[j+len(base)],0,*[ids[i] for i in row],0]))+'\n' for j,row in enumerate(reasons)).encode()
    if emitted!=raw:raise ValueError('source does not reconstruct byte-exact selected trace')
    signed=[(int(a),int(b),int(c),t=='true') for a,b,c,t in re.findall(r'\(\((\d+),(\d+),(\d+)\),(true|false)\)',source.split('def units : List W40Rules.Unit := [')[1].split(']')[0])]
    if signed!=list(FIXED)+[(5,7,9,positive)]:raise ValueError('Lean unit list differs from the original signed CNF')
    rel='proofs/'+name
    with tempfile.TemporaryDirectory(dir=d) as td:
        w=Path(td)
        for sub in ['data','proofs','reductions','tools']:(w/sub).mkdir()
        (w/'tools/lint.py').symlink_to(root/'upstream-official-lint.py')
        (w/'data/catalog.json').symlink_to(root/'w140-h4-r1-h1/opt/canonical-catalog.json')
        (w/'reductions'/(BASE+'.lean')).symlink_to(d/'reductions'/(BASE+'.lean'))
        (w/rel).symlink_to(src)
        lint=subprocess.run([sys.executable,'-I','tools/lint.py',rel,'data/catalog.json'],cwd=w,capture_output=True,text=True)
        result=json.loads(lint.stdout)
        if lint.returncode or not result.get('ok'):raise ValueError(result)
        (w/'a.cnf').write_text(dimacs);(w/'s.lrat').write_bytes(emitted)
        runner=root/'geometry-h4/lrat-check'
        replay=subprocess.run([str(runner),str(w/'a.cnf'),str(w/'s.lrat')],cwd=w,capture_output=True,text=True)
        if replay.returncode or 'VERIFIED' not in replay.stdout:raise ValueError(replay.stdout+replay.stderr)
    record=dict(source=rel,bytes=src.stat().st_size,source_sha256=sha256(src.read_bytes()).hexdigest(),exact_child=result['target'],lint=result,exit=lint.returncode,cnf_sha256=sha256(dimacs.encode()).hexdigest(),active_geometric_rows=len(base),learned=len(steps),ordered_hints=sum(map(len,reasons)),signed_units=signed,raw_lrat_sha256=sha256(raw).hexdigest(),source_extracted_lrat_sha256=sha256(emitted).hexdigest(),c_checker_sha256=sha256(runner.read_bytes()).hexdigest(),c_checker_exit=replay.returncode,c_checker_stdout=replay.stdout)
    (d/(label+'-source-receipt.json')).write_text(json.dumps(record,indent=2)+'\n')
    return (child,result['ok'],len(base),len(steps))
if __name__=='__main__':
    for h in ('H1','H2'):print(check(h),flush=True)

"""Render both registered child targets with W93's original checked RUP kernel and the eighth unit."""
from argparse import ArgumentParser,Namespace
from contextlib import redirect_stdout
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,io,json,subprocess,sys
d=Path(__file__).resolve().parent
root=d.parents[1]
sys.path.insert(0,str(root/'geometry-h1'))
import render
from case_bridge import bridge
from geometric_cnf import instance
BASE='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1.R1'
NS='OMA.R_'+BASE.replace('.','_')

def by_branch(child):
    return {'H1':('negative',False),'H2':('positive',True)}[child]

def generate(child,src,cert):
    label,pol=by_branch(child)
    original_module=render.module;original_root=render.ROOT
    def module(n,path):
        if n=='geometric_cnf':
            mod=original_module(n,original_root/'geometric_cnf.py')
            if any(v[:3]==(5,7,9) for v in mod.FIXED):raise ValueError('split assumption already fixed')
            mod.FIXED=[*mod.FIXED,(5,7,9,pol)]
            return mod
        return original_module(n,path)
    oldbridge=render.bridge
    parent=d/'reductions'/(BASE+'.lean')
    template=next((render.W93/'proofs').glob('*.lean')).read_text()
    resolved=bridge(render,template,child,parent,NS)
    try:
      with TemporaryDirectory(dir=d) as t:
        render.ROOT=Path(t)/'case';render.module=module;render.bridge=lambda *_:resolved
        log=io.StringIO()
        with redirect_stdout(log):render.run(Namespace(reference=False,output=src,certificate=cert))
        info=json.loads(log.getvalue())
    finally:
      render.module=original_module;render.ROOT=original_root;render.bridge=oldbridge
    s=src.read_text()
    s=render.checked_change(s,'((7,9,10),true)]','((7,9,10),true),((5,7,9),'+str(pol).lower()+')]')
    s=render.checked_change(s,'import OMAReductions.R_'+'.'.join(BASE.split('.')[:-2]).replace('.','_')+'\n','import OMAReductions.R_'+BASE.replace('.','_')+'\n')
    a=s.index('/-! Credit:');z=s.index('-/',a)+2
    s=s[:a]+'''/-! Credit: @tharunekam. The input follows @paulogeyer's finite Erdős 107
reduction (PR 168678). W40 supplied the geometric rule semantics, and W93
supplied the verified reverse unit propagation replay. W126 generated this
independent certificate for the extra orientation at points 5, 7 and 9. -/'''+s[z:]
    src.write_text(s)
    variables,rows=instance()
    pivot=variables.index(('color',5,7,9))+1
    dimacs='p cnf %d %d\n'%(len(variables),len(rows)+1)+''.join(' '.join(map(str,c))+' 0\n' for _,c in rows)+str(pivot if pol else -pivot)+' 0\n'
    if sha256(dimacs.encode()).hexdigest()!=info['cnf_sha256']:raise ValueError('CNF hash mismatch')
    with TemporaryDirectory(dir=d) as td:
        tmp=Path(td);(tmp/'case.cnf').write_text(dimacs);(tmp/'case.lrat').write_bytes(gzip.decompress(cert.read_bytes()))
        checker=root/'geometry-h4/lrat-check'
        run=subprocess.run([str(checker),str(tmp/'case.cnf'),str(tmp/'case.lrat')],capture_output=True,text=True)
        if run.returncode or 'VERIFIED' not in run.stdout:raise ValueError(run.stdout+run.stderr)
    if len(s.encode())>524288:raise ValueError('child exceeds size limit')
    return info|{'branch':child,'polarity':label,'literal':pivot if pol else -pivot,'bound_units':8,'bytes':len(s.encode()),'source_sha256':sha256(s.encode()).hexdigest(),'checker_exit':run.returncode,'checker_stdout':run.stdout}

if __name__=='__main__':
    for child in ['H1','H2']:
        label,_=by_branch(child);out=d/(BASE+'.'+child+'.lean')
        result=generate(child,out,d/(label+'.lrat.gz'))
        (d/(label+'-child.json')).write_text(json.dumps(result,indent=2)+'\n')
        print(child,result['bytes'],result['source_sha256'],flush=True)

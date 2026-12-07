"""Rebuild stock-kernel sparse graph certificates and retain their source and byte digests."""
from pathlib import Path
import gzip,hashlib,json,os,shutil,subprocess,sys
src=Path(__file__).resolve().parent
r=Path(sys.argv[2]).resolve();r.mkdir(parents=True,exist_ok=True)
kind=sys.argv[1];linear=src/'sparse-nine';shape=src/'sparse-shapes';direct=linear/'direct'
env=dict(os.environ,LEAN_PATH=str(r),PYTHONUTF8='1')
def command(*args,ok=0):
    p=subprocess.run([str(a) for a in args],cwd=r,env=env,capture_output=True,text=True,encoding='utf-8',errors='replace')
    output=p.stdout+p.stderr
    print(output,flush=True,end='')
    if p.returncode!=ok:raise RuntimeError((args,p.returncode,output[-2000:]))
    return output

def cp(path):shutil.copyfile(path,r/path.name)
version=command('lean','--version')
entries=[]
def check(module):
    file=r/(module+'.lean')
    arg=['lean','-j1','-o',module+'.olean',file.name]
    print(' '.join(arg),flush=True)
    output=command(*arg)
    if any(bad in output for bad in ('sorryAx','Lean.ofReduceBool','Lean.trustCompiler','error:')):
        raise RuntimeError(output)
    entries.append(dict(module=module,command=arg,status=0,stdout=output,sha256=hashlib.sha256(file.read_bytes()).hexdigest()))
    (r/'receipt.json').write_text(json.dumps(dict(lean=version.strip(),target=kind,records=entries),indent=2)+'\n',encoding='utf-8')
if kind=='terminal':
    cp(linear/'SparseNineTerminalCore.lean');check('SparseNineTerminalCore')
    command(sys.executable,linear/'emit_sparse_nine_terminals.py',linear/'terminal-witnesses.jsonl.gz.hex',r,0,131)
    for i in range(131):check('SparseTerminalPage'+str(i))
    cp(linear/'SparseAllNineTerminals.lean');check('SparseAllNineTerminals')
    assert 'All.all_obstructed' in entries[-1]['stdout']
elif kind=='shape':
    for s in ('SparseMarkedAtlas','SparseMarkedCheck'):
        cp(shape/(s+'.lean'));check(s)
    for n in (9,10):
        command(sys.executable,shape/'emit_marked_atlas.py',shape/'ten-marked-atlas.tsv',r,n)
        for m in json.loads((r/f'atlas{n}.json').read_text())['check_order']:check(m)
        assert f'N{n}.classification' in entries[-1]['stdout']
    cp(shape/'SparseMarkedEdges.lean');check('SparseMarkedEdges')
elif kind=='rup':
    cp(direct/'SparsePrefixCNF.lean');check('SparsePrefixCNF')
    command(sys.executable,direct/'physical_pilot.py',direct/'root5359-q1.json.gz.hex','actual.cnf')
    cnf=(r/'actual.cnf').read_bytes().replace(b'\r\n',b'\n')
    assert hashlib.sha256(cnf).hexdigest()=='a45c4438cfc84ce1f8cef6bfda08e1882d593c2498032998660aad24eccfa74c'
    signed=gzip.decompress(bytes.fromhex((direct/'seven-prefix-pilot.lrat.gz.hex').read_text()))
    assert hashlib.sha256(signed).hexdigest()=='98f632227d03dd74d1dda26c5f60f53421c5c1f5b0df63c46270b03900ab9967'
    (r/'signed.lrat').write_bytes(signed)
    command(sys.executable,direct/'emit_rup_terms.py','actual.cnf','signed.lrat','SparseRUPFull.lean')
    command(sys.executable,direct/'split_rup_terms.py','SparseRUPFull.lean',r)
    for m in json.loads((r/'SparseOrdinaryRUP-sources.json').read_text())['order']:check(m)
    assert 'SparseKernelRUP.unsat' in entries[-1]['stdout']
    cp(direct/'SparseRUPLogic.lean');check('SparseRUPLogic')
else:raise ValueError(kind)

"""Regenerate a complete geometric exclusion for the list of five-hole signatures."""
from pathlib import Path
import hashlib, json,lzma,sys,subprocess,shutil
from open_cap import model
def run():
    root=Path(__file__).resolve().parent
    src=(root.parent/'worker-w10/research/math-fleet/workers/w10/runs/20261203T1455Z-new-math/packing35/source-audit/release-0937')
    sys.dont_write_bytecode=True
    sys.path.insert(0,str(src))
    from trim import trim
    m,cl,ts,vs=model(33,16,5)
    patterns=sorted({tuple(sorted(tuple(z) for z in json.loads(line)['holes'])) for line in Path('cap-five-patterns.jsonl').read_text().splitlines()})
    assert len(patterns)==12
    cl.extend(tuple(-vs[z] for z in h) for h in patterns)
    cnf=Path('cap-five-exhaustion.cnf')
    cnf.write_text(f'p cnf {m} {len(cl)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
    raw=Path('cap-five-exhaustion.raw.lrat'); compressed=Path('cap-five-exhaustion.trim.lrat.xz'); plain=Path('cap-five-exhaustion.trim.lrat')
    cad='/workspace/scratch/993f2fea07fd/lean-env/lean-4.33.1-linux/bin/cadical'
    out=subprocess.run([cad,'-q','--lrat','--no-binary',str(cnf),str(raw)],capture_output=True)
    assert out.returncode==20,out.stdout
    receipt=trim(raw,cnf,compressed)
    with lzma.open(compressed,'rb') as i,plain.open('wb') as w:shutil.copyfileobj(i,w)
    checked=subprocess.run(['node',str(src/'check_lrat.mjs'),str(cnf),str(plain)],capture_output=True,text=True,check=True)
    receipt['checker']=json.loads(checked.stdout);receipt['patterns']=patterns
    Path('cap-five-exhaustion-receipt.json').write_text(json.dumps(receipt,indent=2));print(checked.stdout,flush=True)
if __name__=='__main__':run()

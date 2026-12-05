import argparse,hashlib,json,os,re,shutil,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[1]
lean=root/'checker-runtime/lean/bin/lean'
dependencies=[root/d for d in ('new-run/order-construction','new-run/pentagons','new-run/host-deletion','next-factor','new-run/factor/build','new-run/turan','new-run/turan-bridge')]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
parser=argparse.ArgumentParser(description='Rebuild regular graph modules and audit a fresh Lean import.')
parser.add_argument('extra_modules', nargs='*')
parser.add_argument('--receipt', default='apex-orders-kernel.json')
args=parser.parse_args()
names=['ApexAmbient','ApexPorts','ApexDegree','WithinClass','ApexOrders']+args.extra_modules
records={}
with tempfile.TemporaryDirectory(dir=here) as tmp:
    build=Path(tmp)
    env={**os.environ,'LEAN_PATH':os.pathsep.join(map(str,[build,*dependencies]))}
    def run(*args):
        r=subprocess.run([str(lean),'-j1',*map(str,args)],cwd=build,env=env,capture_output=True,text=True)
        log=r.stdout+r.stderr
        if r.returncode or re.search(r"\bsorryAx\b|declaration uses 'sorry'|: error:",log):
            raise ValueError(f'{args}: {r.returncode}: {log}')
        return log.splitlines()
    syms=[]
    for name in names:
        src=here/(name+'.lean')
        mod=build/src.name
        shutil.copyfile(src,mod)
        report=run('-o',name+'.olean',mod.name)
        symbols=["Ramsey552."+name+'.'+s for s in re.findall(r'^#print axioms ([\w]+)$',mod.read_text(),re.M)]
        assert symbols and all(any("'"+sym+"'" in l for l in report) for sym in symbols)
        syms+=symbols
        records[name]={"sha256":sha(src),"exit_code":0,"reports":report}
    probe=build/'ImportApex.lean'
    probe.write_text(''.join('import '+n+'\n' for n in names)+''.join('#print axioms '+n+'\n' for n in syms))
    fresh=run(probe.name)
    allow={'propext','Classical.choice','Quot.sound'}
    for sym in syms:
        l,=[l for l in fresh if "'"+sym+"'" in l]
        if 'depends on axioms:' in l:assert set(l.partition('[')[2].partition(']')[0].split(', '))<=allow
        else:assert 'does not depend on any axioms' in l
    rec={"toolchain":subprocess.check_output([str(lean),'--version'],text=True).strip(),"compiler_sha256":sha(lean),"modules":records,"fresh_import_exit":0,"fresh_import":fresh,"earlier_finite_construction":"cfdd537518c7eb0f39bf7976a140861a5e29ae74","underlying_kernel_receipt_sha256":sha(dependencies[0]/'prime-partial-complete-kernel.json'),"graph_examples":json.loads((here/'apex-examples.json').read_bytes()),"scope":"Finite regular C4-free constructions. No missing-order or original platform-prize claim."}
    (here/args.receipt).write_text(json.dumps(rec,indent=2,ensure_ascii=False)+'\n')
    print(len(syms),'declarations checked from fresh builds and reimported')

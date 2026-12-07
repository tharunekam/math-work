import pathlib,re,subprocess,concurrent.futures,os,shutil,time
import sys
if len(sys.argv) != 3:
    raise SystemExit("usage: python3 split-base-count.py FiniteBaseCount.lean OUTPUT_DIRECTORY")
src=pathlib.Path(sys.argv[1]).read_text()
root=pathlib.Path(sys.argv[2]).resolve()
root.mkdir(parents=True, exist_ok=True)
env={**os.environ, 'LEAN_PATH':str(root)+':'+os.environ['LEAN_PATH']}
first,rest=src.split('set_option maxRecDepth',1)
(root/'BaseCountDefinitions.lean').write_text(first.replace('private def expected','def expected')+'end Erdos203Work.PeriodicDiagonal\n')
def compile(name):
    start=time.monotonic()
    with (root/(name+'.log')).open('w') as log:
        r=subprocess.run(['lean','-o',name+'.olean',name+'.lean'],cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT)
    if r.returncode: raise RuntimeError(name+' failed: '+(root/(name+'.log')).read_text()[-1500:])
    print('checked',name,round(time.monotonic()-start,2),flush=True)
compile('BaseCountDefinitions')
def bg(i):
    name=f'BaseCountBlock{i:02d}'
    out='import BaseCountDefinitions\nnamespace Erdos203Work.PeriodicDiagonal\nset_option maxRecDepth 32768\nset_option maxHeartbeats 0\n'
    out+=f'theorem checkedBlock{i:02d} : blockCount ({i} : Fin 45) = expected {i} := by decide\n'
    (root/(name+'.lean')).write_text(out+'end Erdos203Work.PeriodicDiagonal\n')
    compile(name)
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as exe: list(exe.map(bg,range(45)))
tail='theorem base_count_exact'+rest.split('theorem base_count_exact',1)[1]
body='\n'.join(f'import BaseCountBlock{i:02d}' for i in range(45))+'\nnamespace Erdos203Work.PeriodicDiagonal\n'
body+='theorem blockCount_exact (b : Fin 45) : blockCount b = expected b := by\n  fin_cases b\n'
body+=''.join(f'  · exact checkedBlock{i:02d}\n' for i in range(45))+'\n'+tail
(root/'FiniteBaseCount.lean').write_text(body);compile('FiniteBaseCount')

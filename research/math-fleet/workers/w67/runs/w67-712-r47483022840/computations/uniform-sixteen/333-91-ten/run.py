"""Check the E333/A91 ten-hole exclusion and the eleven/twelve-hole singleton cut."""
import gzip,hashlib,json,shutil,subprocess,sys,tempfile
from pathlib import Path
R=Path(__file__).resolve().parent
base=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else R.parent/'package'
def binary(name,h,input=b''):
    result=subprocess.run([str(tmp/name),str(h)],input=input,capture_output=True,check=True,cwd=tmp)
    return result.stdout,result.stderr.decode()
def replay(file,h):
    result=subprocess.run([sys.executable,str(R/file),str(h)],cwd=tmp,check=True,capture_output=True)
    return result.stdout
metrics={}
with tempfile.TemporaryDirectory() as d:
    tmp=Path(d)
    for f in R.glob('*-dual-*.json'):shutil.copy(f,tmp/f.name)
    for name,src in [('triangle_rows',base),('triangle_codegrees',base),('maximal_single',base),('single_cells',R),('pair_cells',R),('triple_pack',R)]:
        subprocess.run(['c++','-std=c++20','-O3',str(src/(name+'.cpp')),'-o',str(tmp/name)],check=True)
    for h in [10,11,12]:
        raw,_=binary('triangle_rows',h)
        strong,_=binary('triangle_codegrees',h,raw)
        assert min(int(l.split()[8]) for l in strong.splitlines())==4
        triple,_=binary('triple_pack',h,strong)
        assert triple.decode().strip().endswith('outside 0')
        m=metrics[str(h)]=dict(rows=len(strong.splitlines()),triples=triple.decode().strip())
        if h<=10:
            one,_=binary('maximal_single',h)
            assert one.decode().strip().endswith('patterns 0')
            cfg,_=binary('pair_cells',h,strong);(tmp/f'paircfg-{h}.txt.gz').write_bytes(gzip.compress(cfg,mtime=0))
            pair=replay('pair_replay.py',h);assert len(pair.splitlines())==4
            (tmp/'pairdualpass-10.txt').write_bytes(pair)
            terminal=replay('seven_replay.py',h);assert len(terminal.splitlines())==36 and all(l.endswith(b' 0') for l in terminal.splitlines())
            m.update(labelled_pair_configurations=len(cfg.splitlines()),surviving_pair_profiles=4,seven_point_systems=len(terminal.splitlines()),terminal_positive=0)
        else:
            pos,_=binary('single_cells',h)
            (tmp/f'onetotal-{h}.txt').write_bytes(pos)
            assert replay('single_replay.py',h)==b''
            m.update(singletons=len(pos.splitlines()),singleton_positive=0)
        print(json.dumps(m),flush=True)
f=R/'receipt.json'
if f.exists():assert json.loads(f.read_text())==metrics
else:f.write_text(json.dumps(metrics,indent=2)+'\n')

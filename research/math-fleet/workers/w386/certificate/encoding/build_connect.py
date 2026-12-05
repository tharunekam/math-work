from pathlib import Path
from hashlib import sha256
import os,json,subprocess,sys
q=Path(__file__).resolve().parent
opts=q.parent/'opt-upstream'
work=q/'H3-c48-ground'
lean=Path(sys.argv[1]).resolve()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,q,opts/'lex-H3-c48',opts/'lex-geometry',opts])))
for mod in sys.argv[2:]:
    assert mod in ('Basis','Connect')
    args=[str(lean),'-j1','-M','900','-o',mod+'.olean',mod+'.lean']
    r=subprocess.run(args,cwd=work,env=env,capture_output=True,text=True)
    (work/(mod+'.log')).write_text(r.stdout+r.stderr)
    print(mod,r.returncode,r.stdout+r.stderr,flush=True)
    r.check_returncode()
    if mod=='Connect':
        t=subprocess.run([str(lean),'-j1','--stdin'],input='import Connect\n#print axioms W386Basis.countermodel\n#print axioms W386Basis.finiteOutcome\n',text=True,env=env,cwd=work,capture_output=True,check=True)
        print(t.stdout,flush=True)
        assert len(t.stdout.splitlines())==2 and all(x.endswith('[propext, Classical.choice, Quot.sound]') for x in t.stdout.splitlines())
        (work/'connected.json').write_text(json.dumps(dict(stdout=t.stdout,compiler=subprocess.check_output([str(lean),'--version'],text=True).strip(),modules={m:sha256((work/(m+'.lean')).read_bytes()).hexdigest() for m in ('Basis','Connect','GroundConclusion')},geometric=5576,lexical=18,total=5594),indent=2)+'\n')

"""Run the pinned native verifier with its large temporary setup solely in RAM."""
from pathlib import Path

p=Path('focused-native/leased-check.py').resolve()
source=p.read_text()
old="setup.write_text(json.dumps(dict(name=args.module,package=None,isModule=True,imports=imports,dynlibs=[],plugins=[],options={},importArts=art)))"
replacement="""setupfd=os.memfd_create('lean-native-setup',os.MFD_CLOEXEC);handles.append(setupfd)
with os.fdopen(os.dup(setupfd),'w') as f:json.dump(dict(name=args.module,package=None,isModule=True,imports=imports,dynlibs=[],plugins=[],options={},importArts=art),f)
os.lseek(setupfd,0,os.SEEK_SET);setup=Path('/proc/self/fd/'+str(setupfd))"""
assert source.count(old)==1
import sys
sys.path.insert(0,str(p.parent))
exec(compile(source.replace(old,replacement),str(p),'exec'),{'__name__':'__main__','__file__':str(p)})

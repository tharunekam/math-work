"""Assemble the exact exponent-seven proof candidate from immutable W43 and W99 inputs."""
from pathlib import Path
import re, sys
base=Path(sys.argv[1])
here=Path(__file__).resolve().parent
dest=Path(sys.argv[2])
target='Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2'
mod='OMAReductions.R_'+target.rsplit('.',1)[0].replace('.','_')
dirs=['optimized','bridge','proof_composition','proof_composition/sharp','proof_composition/sharp/strong_staging','proof_composition/rank','proof_composition/automatic']
modules={}
external=set()
def load(name):
    if name.startswith(('Mathlib','OMA','Lean.','Init','Std.')):
        if name.startswith('Mathlib'): external.add(name)
        return
    if name in modules: return
    if name=='SevenHighStrongData': return load('SevenHighStrong')
    path=next(base/d/(name+'.lean') for d in dirs if (base/d/(name+'.lean')).exists())
    source=path.read_text()
    for dep in re.findall(r'^import (\S+)',source,re.M):load(dep)
    # A section preserves each source module's local open declarations.
    keep=[]
    for line in source.splitlines():
        if re.match(r'^(import |#print |local notation "ℕ" => Nat|set_option autoImplicit false)',line):continue
        keep.append(line.replace('/-!', '/-'))
    modules[name]='section\n'+'\n'.join(keep)+'\nend\n'
for n in ('SevenAssembly','SevenHighGlobal','AutomaticCutoff','SharpFixedPacking'):load(n)
# The high sparse replay uses W43's ten recorded boundary overrides.
high=(base/'generator/complete_high_boundary_override.txt').read_text().replace('globalGuard','SevenHighGlobal.sharpOk')
fixed=(here/'FixedSearch.lean').read_text()
parts=(here/'HighParts10000.lean').read_text()
main=(here/'Conclusion.lean').read_text()
body=['import '+mod]+['import '+n for n in sorted(external)]+['','/- Exponent-seven case of Erdős 1052. Credits: @tharunekam; the finite path method adapts @nocluetoday PR 52334 and its credited ancestors. Individual source provenance is retained below. -/','']
assembled='\n'.join(body)+'\n'+'\n'.join(modules.values())+'\n'+fixed+'\nnamespace W99.High\n'+high+'\nend W99.High\n'+parts+'\n'+main
dest.mkdir(parents=True,exist_ok=True)
out=dest/(target+'.lean');out.write_text(assembled)
print(len(assembled.encode()),len(modules),out)

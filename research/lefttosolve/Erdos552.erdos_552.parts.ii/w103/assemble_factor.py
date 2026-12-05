"""Assemble one exact proof file from the checked scalar, finite, and graph modules."""
import hashlib,json,re
from pathlib import Path

def isolate_private_helpers(module, source):
    # Inside a single Lean file, an open namespace exposes private declarations
    # that would be invisible through an imported module.
    collisions = {
        'CountInvariance': ('sumCongr', 'sumZero', 'sumAdd'),
        'TerminalCounting': ('sumAdd',),
    }
    for helper in collisions.get(module, ()):
        assert f'private theorem {helper} ' in source
        private_name = module[0].lower() + module[1:] + helper[0].upper() + helper[1:]
        assert private_name not in source
        source = re.sub(r'(?<![\w.])' + helper + r'\b', private_name, source)
    return source

script=Path(__file__).resolve().parent
if (script/'factor'/'factor-modules.json').is_file():
    local=script/'factor'
    factor=old=script
else:
    root=script.parents[1]
    local=root/'next-factor';factor=script.parent/'factor';old=root/'erdos552-rank'
modules=['CutIncidence','ExpansionThreshold','DegreeThreshold','FactorArithmetic','FactorCut','GraphCut','GraphDegree','GraphExpansion','GraphToughness','GraphFactorCut','GraphFactorLocal',*json.loads((local/'factor-modules.json').read_bytes())['order'],'GraphTutte','GraphGadgetMate','GraphIncidence','GraphOddCuts','GraphOriginalCuts','GraphRegular'];assert len(modules)==len(set(modules))
key='Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1'; ns='R_'+re.sub('[^a-zA-Z0-9]','_',key)
written=[];parts=[f'import OMAReductions.{ns}\nimport Mathlib\n\n/-!\n# Spanning even-regular factors near the quadrilateral-free degree bound\n\nTwo-path counting bounds graph cuts and finite components. We check the Tutte inequalities for the prescribed deletion degrees, extract that factor with the half-edge matching gadget, and take its complement in the original graph.\n-/'];source_id={}
for name in modules:
 p=next((d/(name+'.lean') for d in [script,factor,local,old] if (d/(name+'.lean')).is_file()),None);assert p is not None,name
 b=p.read_bytes();s=b.decode();ins=re.findall(r'^import (\S+)$',s,re.M);assert all(i.split('.')[0] in ('Mathlib','Lean','Std','Init') or i in written for i in ins),(name,ins,written)
 s=isolate_private_helpers(name,s)
 s=re.sub(r'^import [^\n]+\n','',s,flags=re.M);s=re.sub(r'^#print axioms [^\n]+\n?','',s,flags=re.M);s=re.sub(r'/\-!','/-',s);parts.append(s.strip());source_id[name]=hashlib.sha256(b).hexdigest();written.append(name)
parts.append(f'theorem OMA.solution : OMA.{ns}.H1 := Ramsey552.GraphRegular.scheduled\n');out=script/'assembled';out.mkdir(exist_ok=True);p=out/(key+'.H1.lean');p.write_text('\n\n'.join(parts));(out/'sources.json').write_text(json.dumps({'proof':p.name,'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'modules':source_id},indent=2)+'\n');print(len(modules),p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())

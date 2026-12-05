"""Adapt the actual Apache-2.0 Lax implementation to the single submitted Lean module."""
from pathlib import Path
import hashlib
import json
import re
import subprocess


D=Path(__file__).resolve().parent
source='7fadbfd005b359a66ccc1165b2d1becddb2906b8'
target='opg-refuting-random-3sat-instances-on-o-n-clauses-weak-form.R2.H1.R1.H3'
parent='OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1'
prereq='OMAReductions.'+parent.removeprefix('OMA.')
def git(*args):return subprocess.check_output(['git','--git-dir='+str(D/'library.git'),*args]).decode()
paths=git('ls-tree','-r','--name-only',source).splitlines()
modules={p.split('/',1)[1][:-5].replace('/','.'):p for p in paths if p.endswith('.lean') and p.startswith(('proofs/','concepts/'))}
seen=set();mathlib=set();chunks=[];used=[]


def module(name):
    if name in seen:return
    seen.add(name)
    p=modules[name];text=git('show',source+':'+p);imports=re.findall(r'^import (\S+)$',text,re.M)
    for imp in imports:
        if imp.startswith('Mathlib.'):mathlib.add(imp)
        else:module(imp)
    if name=='Lax218471.Combinators':return  # This file contains only the three original contract placeholders.
    if name=='Lax218471.Substitution':
        # ioStore is the sole definition in that interface. Actual compile and polytime are proved below.
        decl=re.search(r'(?ms)^def ioStore .*?\n\n',text).group(0).strip()
        text='namespace Lax218471.Substitution\n\nopen Subroutine Programs PolynomialTime\n\n'+decl+'\n\nend Lax218471.Substitution\n'
    else:
        text=re.sub(r'^import [^\n]*\n','',text,flags=re.M)
        text=text.replace('set_option backward.isDefEq.respectTransparency false\n','')
        text=text.replace('/-!','/-')
    assert not re.search(r'(?m)^\s*(axiom|set_option|import)\b',text)
    chunks.append('-- Original module '+name+'\nsection\n\n'+text.strip()+'\n\nend\n')
    used.append({'module':name,'path':p,'git_blob':git('rev-parse',source+':'+p).strip()})


module('Lax218471Proofs.Combinators')
header="""/-!
# Sequential composition of polynomial-time stack Turing machines

The machine, its simulation, its polynomial running-time proof, and its general
composition theorem are the work of Szymon Toruńczyk and GPT in `lax-218471`,
published under Apache-2.0 in `szymtor/compositional-polytime`, commit
`7fadbfd005b359a66ccc1165b2d1becddb2906b8`. The parent reduction by
@chenran818 identifies that work as a source for this step. This adaptation
specializes the proved theorem to a shared binary alphabet and the registered
input and output encodings. It combines the transitive implementation modules
and retains the definitions and proofs used by the specialization.

Source: https://github.com/szymtor/compositional-polytime/tree/7fadbfd005b359a66ccc1165b2d1becddb2906b8
License: https://www.apache.org/licenses/LICENSE-2.0
-/"""
solution=f'''theorem OMA.solution : {parent}.H3 := by
  intro β eb h f hh hf
  exact Lax218471Proofs.Combinators.comp
    (ea := (id : List Bool → List Bool)) (eb := (id : List Bool → List Bool))
    (ec := eb) (f := h) (g := f) hh hf
'''
out='import '+prereq+'\n'+''.join('import '+m+'\n' for m in sorted(mathlib))+'\n'+header+'\n\n'+'\n'.join(chunks)+'\n'+solution
folder=D/'packet';(folder/'proofs').mkdir(parents=True,exist_ok=True);path=folder/'proofs'/(target+'.lean');path.write_text(out)
(folder/'THIRD-PARTY-LICENSE.txt').write_text(git('show',source+':LICENSE'))
record={'project':'https://github.com/szymtor/compositional-polytime','commit':source,'authors':['Szymon Toruńczyk','GPT'],'license':'Apache-2.0','project_lean':'4.33.0','project_mathlib':'db584cd6d46c92f209a44c0f1c829460d327499d','modules':used,'target':target,'sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size}
(folder/'attribution.json').write_text(json.dumps(record,indent=2)+'\n');print(record['bytes'],record['sha256'],len(used),'implementation modules')

"""Regenerate every wide real cell from the original pin shapes and replay its exact problem."""
import importlib.util
import json
from pathlib import Path
import subprocess

root=Path(__file__).resolve().parent
load=importlib.util.spec_from_file_location('wide_real',root/'wide-real.py')
solver=importlib.util.module_from_spec(load)
load.loader.exec_module(solver)
generate="""
const M=require('./manifest.js'),W=require('./wide-export.js'),S=require('./shapes.js');
const list=[];for(const m of [false,true])for(const [i,z]of S.classify(m).entries())if(z.seed.dim>3)list.push({m,i,k:'sections-'+(m?'mixed':'end')+'-'+i+'.json'});
list.sort((a,b)=>a.k<b.k?-1:a.k>b.k?1:0);
console.log(JSON.stringify(list.flatMap(q=>W.input(M.host(q.m,q.i)))));
"""
rows=json.loads(subprocess.check_output(['node','-e',generate],cwd=root,text=True))
receipt=json.loads((root/'wide-closed.json').read_text())['results']
assert len(rows)==len(receipt)==68
for i,(cell,expected) in enumerate(zip(rows,receipt)):
    result=solver.run(cell)
    assert result==expected and result['decision']=='unsat',(i,result)
print(f'{len(rows)} real cells unsatisfiable; Z3 '+solver.z.Z3_get_full_version().decode())

"""Produce an explicit decision tree for a closed cube of the actual H4 negation."""
from pathlib import Path
from simplify_units import simplify
from replay_cube import run
import json,subprocess
root=Path(__file__).resolve().parent
sub=root/'subtree'
cube=json.loads((sub/'replay.json').read_text())['initial_split_cube']
m=simplify(root.parent/'certificate/h4.cnf',sub/'units.cnf',cube)
(sub/'units.json').write_text(json.dumps(m))
assert m['surviving_variables']>0
s=(root/'tawSolver.cpp').read_text()
tag='DLL_return_t dll(const Lit x) {'
s=s.replace(tag,'std::ofstream tree_out("decisions.txt");\n'+tag)
s=s.replace('if (push_unit_clause.contradiction()) goto only_neg_units;', 'if (push_unit_clause.contradiction()) { tree_out << "0 "; goto only_neg_units; }')
s=s.replace('{const Lit y = branching_literal();','{const Lit y = branching_literal(); tree_out << y << " ";')
s=s.replace('const Lit x = branching_literal();','const Lit x = branching_literal(); tree_out << x << " ";')
(root/'tawTree.cpp').write_text(s)
subprocess.run(['g++','-std=c++11','-O3','-DNDEBUG',str(root/'tawTree.cpp'),'-o',str(root/'tawTree')],check=True)
with (sub/'tree-log.txt').open('w') as out:
    p=subprocess.run([str(root/'tawTree'),'units.cnf'],cwd=sub,stdout=out,timeout=4)
assert p.returncode==20,p.returncode
z=m['new_variable_to_old']
tree=[(1 if t>0 else -1)*z[abs(t)-1] if t else 0 for t in map(int,(sub/'decisions.txt').read_text().split())]
(sub/'tree-original-variables.json').write_text(json.dumps({'cube':cube,'preorder':tree},separators=(',',':'))+'\n')
print('nodes',len(tree),'branches',sum(x!=0 for x in tree))

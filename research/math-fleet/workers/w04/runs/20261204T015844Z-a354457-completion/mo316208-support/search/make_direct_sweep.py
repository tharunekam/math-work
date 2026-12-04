"""Assemble the small, closed runtime dependency set used in the hosted direct sweep."""
import ast
from pathlib import Path
p=Path(__file__).parent

def definitions(path,names):
    data=path.read_text();syntax=ast.parse(data);selected=[]
    for node in syntax.body:
        key=node.name if isinstance(node,ast.FunctionDef) else node.targets[0].id if isinstance(node,ast.Assign)and isinstance(node.targets[0],ast.Name)else ''
        if key in names:selected.append(ast.get_source_segment(data,node))
    assert len(selected)==len(names),(path,selected,names)
    return '\n\n'.join(selected)+'\n'

s='''\"\"\"Search a disjoint group of C181 mandatory centers for an exact, acyclic upper cap.\"\"\"
import argparse,gzip,hashlib,json,time
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
from ortools.sat.python import cp_model
\n'''
s+=definitions(p/'three_bridge.py',{'ROOT','SEED_PATH','PACKET','git_blob','frozen_seed','pole_table'})
s+=definitions(p/'translated_sat.py',{'cycle_sets'})+definitions(p/'wide_extension.py',{'input_data'})+definitions(p/'direct_cap.py',{'BRIDGES','prime_powers','add_neutrality'})+definitions(p/'paired_cap.py',{'geometry','neutral_group'})
s+="\nDEFAULT=ROOT/'review'/'C181-direct-triangle-automata.json.gz'\n"
s+=definitions(p.parent/'review/direct_triangle_automata.py',{'load','attach'})
s+=definitions(p/'direct_automata.py',{'poles','local_bad','prepare','run'})
s=s.replace("    import sys\n    sys.path.insert(0,str(Path(__file__).parent.parent/'review'))\n    from direct_triangle_automata import attach\n",'').replace('            from paired_cap import neutral_group\n','')
s=s.replace('    for u,t in primary.items():', '''    requested=set(args.centers)
    if not requested or not requested<=centers.keys():raise ValueError(f'Invalid requested centers: {sorted(requested-centers.keys())}')
    model.add(sum(centers[u]for u in requested)==1)
    for u,t in primary.items():''').replace("report={'C':C,", "report={'C':C,'allowed_centers':sorted(requested),");s=s.replace('    callback=Incumbent();st=', '''    if args.validate_only:
        report['solver_status']='VALIDATED_ONLY';args.output.write_text(json.dumps(report,indent=2)+'\\n');return
    callback=Incumbent();st=''')
s+='''\nif __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--centers',required=True,nargs='+',type=int)
    p.add_argument('--output',required=True,type=Path)
    p.add_argument('--seconds',default=1200,type=int)
    p.add_argument('--threads',default=1,type=int)
    p.add_argument('--seed',default=970,type=int)
    p.add_argument('--validate-only',action='store_true')
    p.add_argument('--hint',type=Path)
    args=p.parse_args();args.full=True;args.degree_only=False
    args.output.parent.mkdir(parents=True,exist_ok=True)
    run(args)
'''
(p/'direct_sweep.py').write_text(s)

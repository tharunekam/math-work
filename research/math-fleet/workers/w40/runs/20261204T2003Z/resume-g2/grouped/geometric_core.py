"""Connect a kernel-checked bit-parallel core to its original geometric coloring conditions."""
import argparse
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE.parent/'rup'),str(HERE.parent/'direct-data')]
from semantic_leaf import FIXED, bs, SLOTS
from encode import pack_rule,wire

def metadata(row,variables):
    f=row['family']
    i=row['indices']
    if f=='packet_no_aba':return pack_rule(0,i[:4],SLOTS.index(tuple(i[4:7])) + 4*i[7])
    if f=='fixed':return pack_rule(9,i[:3],i[3])
    if f=='case_unit':return pack_rule(9,variables[i[0]-1]['indices'],i[1])
    tags={'no_true_cup5':1,'no_false_cap6':2,'true_cup3_implies':3,'true_cup4_implies':4,'false_cap4_implies':5,'false_cap5_implies':6,'exclude_joined44':7,'exclude_joined35':8}
    tag=tags[f]
    if 3<=tag<=6:i=[i[0],*i[2:],i[1]]
    return pack_rule(tag,i)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('tree','output'):p.add_argument(name,type=Path)
    p.add_argument('--node',default='n00039')
    p.add_argument('--module',default='PCase39')
    p.add_argument('--case-ns',default='W40PackedBoardCase')
    a=p.parse_args()
    node=a.node
    d=json.loads((a.tree/(node+'-core-mapping.json')).read_text())
    entry=json.loads((a.tree/'TREE.json').read_text())['nodes'][node]
    var=d['variables']
    units=list(FIXED)
    for x in entry['units']:
        v=var[abs(x)-1];assert v['kind']=='orientation'
        units.append((*v['indices'],x>0))
    nms=['h67','h78','hl','hr']+['s'+str(i) for i in range(len(units)-4)]
    source=[f'import {a.module}','import PackedDirect','',f'namespace W40Certificate_{node}',
            'open W40Coloring W40Rules W40Direct W40PackedDirect',
            'def units : List W40Rules.Unit := ['+', '.join(f'(({x},{y},{z}),{bs(b)})' for x,y,z,b in units)+']',
            'def valid (x : Nat × Nat) := W40PackedDirect.rowValid units x.1 x.2']
    pairs=[(metadata(row,var),wire(row['literals'])) for row in d['clauses']]
    groups=[]
    for i in range(0,len(pairs),8):
        g='g'+str(i//8);groups.append(g)
        source.extend([f'def {g} : List (Nat × Nat) := ['+','.join(f'({r},{w})' for r,w in pairs[i:i+8])+']',
                       f'theorem {g}v : {g}.all valid = true := by decide +kernel'])
    proof=groups[-1]+'v'
    for index in reversed(range(len(groups)-1)):
        group=groups[index]
        proof='append_checked (a := '+group+') (b := '+' ++ '.join(groups[index+1:])+') '+group+'v ('+proof+')'
    source+=['theorem append_checked {a b : List (Nat × Nat)} (h : a.all valid = true) (k : b.all valid = true) : (a ++ b).all valid = true := by simp only [List.all_append, h, k, Bool.and_self]', 'def table := '+' ++ '.join(groups),
        'set_option maxRecDepth 16384 in','set_option maxHeartbeats 10000000 in','theorem all_valid : table.all valid = true := by',
        '  exact '+proof,
        'set_option maxRecDepth 16384 in','set_option maxHeartbeats 10000000 in',f'theorem actual : table.map (fun x => wireClause x.2) = {a.case_ns}.formula := by decide +kernel',
        'set_option maxRecDepth 16384 in','set_option maxHeartbeats 10000000 in',f'theorem outcome (h : Coloring) (hp : Packet h)']
    source+=['    ('+n+f' : h {x} {y} {z} = {bs(b)})' for n,(x,y,z,b) in zip(nms,units)]
    source+=['    : Outcome h := by','  apply Classical.byContradiction','  intro hn',
         '  have hu : UnitsHold h units := by','    intro u hu',
         '    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at hu',
         '    rcases hu with '+' | '.join('rfl' for _ in units)]
    source+=['    · exact '+n for n in nms]
    source += [f'  apply {a.case_ns}.refuted (W40PackedDirect.valuation h)','  intro clause hc',
          '  rw [← actual] at hc','  obtain ⟨pair, hpq, rfl⟩ := List.mem_map.mp hc',
          '  exact W40PackedDirect.row_sound hp hn hu (List.all_eq_true.mp all_valid pair hpq)',
          f'end W40Certificate_{node}',f'#print axioms W40Certificate_{node}.outcome']
    a.output.write_text('\n'.join(source)+'\n')
if __name__=='__main__':main()

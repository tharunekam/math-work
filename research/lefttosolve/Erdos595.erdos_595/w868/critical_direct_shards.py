"""Split a direct graph realization into independently checkable leaf blocks."""
import argparse
import json
from pathlib import Path
import re

from critical_direct_graph import generate, lean_clause


def build(data, module, name, dest, width):
    full=generate(data,module,name)
    pre,proof=full.split('  apply no_assignment a\n',1)
    proof=proof.split('\nend ',1)[0].strip('\n')
    chunks=re.split(r'(?m)^  · ',proof)[1:]
    leaves=data['leaves']
    if len(chunks)!=len(leaves):
        raise ValueError('cannot locate a graph proof for each clause')
    n=int(re.match(r'n(\d+)-',data['case'])[1])
    d=len(data['representatives'])
    partial='-partial-' in data['case']
    mask='weakMask profile.1' if partial else 'prescribed profile'
    graphSpace='W868.GraphMaskLeaves' if partial else 'W868.GraphLeaves'
    namespace='namespace '+name
    prefix=module+'Graph'
    root=prefix+'Data'
    common,rest=pre.split(namespace,1)
    common=common.replace('import '+module+'\n','')
    base=rest.split('\n/- Direct edge-variable CNF',1)[0]
    dest.mkdir(parents=True,exist_ok=True)
    def write(mod,content):
        (dest/(mod.split('.')[-1]+'.lean')).write_text(content)
    write(root,common+namespace+base+'\nend '+name+'\n')
    imports=[]
    prelude=['import '+root,'',namespace,'',
             'open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles '+graphSpace+' Std.Sat','']
    proofsetup=pre.split('  have support : ',1)[1]
    proofsetup='  have support : '+proofsetup.rstrip('\n')
    hypotheses=['(G : SimpleGraph (Fin '+str(n)+'))',
                '(numbering : ∀ (x y : Fin '+str(n)+') b, '+mask+' x y = some b → (G.Adj x y ↔ b=true))',
                '(free : G.CliqueFree 4)','(hard : ¬G.Colorable 4)',
                '(cap : Nat.card G.edgeSet ≤ 28)',
                '(degree : ∀ x : Fin '+str(n)+', '+str(d)+' ≤ Nat.card (G.neighborSet x))']
    params=['G','numbering','free','hard','cap','degree']
    final=[]
    selections=[]
    for start in range(0,len(leaves),width):
        rows=leaves[start:start+width]
        flags=[True,True,
               any('not_clique' in r or 'not_independent' in r for r in rows),
               any('four_coloring' in r or 'not_independent' in r for r in rows),
               any('independent_complement_budget' in r or 'not_independent' in r for r in rows),
               any(any(k in r for k in ('degree_vertex','independent_complement_budget','not_independent')) for r in rows)]
        nm='graphRows'+str(start)
        slice_module=prefix+'Slice'+str(start)
        imports.append('import '+slice_module)
        lines=[*prelude,'set_option maxHeartbeats 4800000 in','set_option maxRecDepth 16000 in',
               'theorem '+nm+' '+'\n    '.join(h for h,f in zip(hypotheses,flags) if f)+' :']
        outcomes=['CNF.Clause.eval (edgeValue G) '+lean_clause(r['literals'])+' = true' for r in rows]
        lines.extend(['    '+' ∧\n    '.join(outcomes)+' := by','  classical',proofsetup])
        if len(rows)>1:
            lines.append('  refine ⟨'+','.join('?'+'_' for _ in rows)+'⟩')
            lines.extend('  · '+s.rstrip() for s in chunks[start:start+len(rows)])
        else:
            lines.append('  '+chunks[start].rstrip())
        lines+=['','end '+name,'','#print axioms '+name+'.'+nm,'']
        write(slice_module,'\n'.join(lines))
        final.append('  have facts'+str(start)+' := '+nm+' '+' '.join(h for h,f in zip(params,flags) if f))
        for i in range(len(rows)):
            proj=('.2'*i)+('.1' if i+1<len(rows) else '')
            selections.append('  · exact facts'+str(start)+proj)
    head=pre[pre.index('/- Direct edge-variable CNF'):].split('  have support',1)[0]
    final_text=['import '+module,*imports,'',namespace,'',
                'open W868.DimacsPairs W868.CriticalBlocks W868.SatProfiles '+graphSpace+' Std.Sat','',
                head.rstrip(),*final,'  apply no_assignment (edgeValue G)',*selections,'',
                'end '+name,'','#print axioms '+name+'.colorable','']
    write(prefix,'\n'.join(final_text))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('leaves',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--module',required=True)
    p.add_argument('--namespace',required=True)
    p.add_argument('--width',type=int,default=16)
    a=p.parse_args()
    if not 1<=a.width<=64:
        p.error('width must be between 1 and 64 clauses')
    build(json.loads(a.leaves.read_text()),a.module,a.namespace,a.dest,a.width)

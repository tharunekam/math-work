"""Build the semantic implication for the registered parent and its three exact canonical leaves."""
from pathlib import Path
from compact_bridge import rewrite
from central_search import HERE, ROOT, TARGET, SPLIT, PARENT, exact_source, formula

TEMPLATE=ROOT/'new-run/signotope-siblings/H2/bridge/SemanticToH2.lean'
REFERENCE=ROOT/'new-run/signotope-siblings/H2/W93Reference.lean'


def bridge(cases):
    old=TEMPLATE.read_text()
    header=old[old.index('namespace W136Bridge'):old.index('theorem semanticToH2')].replace('W136Bridge','W386Bridge')
    header=rewrite(header)
    cases_block=old[old.index('  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩ := h'):old.index('end W136Bridge')]
    # Take the canonical types of mono, chain, and joined directly from the fixed Git object.
    raw=exact_source(PARENT).split('def H2 : Prop :=',1)[1]
    definitions=raw[raw.index('  let mono '):raw.index('  packet →')]
    definitions=definitions.replace('  let mono ','private abbrev Mono (g : Coloring) ').replace('  let chain ','\nprivate abbrev Chain (g : Coloring) ').replace('  let joined ','\nprivate abbrev Joined (g : Coloring) ').replace('chain A false ∧ chain B true','Chain g A false ∧ Chain g B true')
    result=header+definitions+'\nprivate theorem resultOfOutcome {g : Coloring} (hp : Packet g)\n    (no5 : ¬ Mono g true 5) (no6 : ¬ Mono g false 6)\n    (out : Outcome g) : Joined g 4 4 ∨ Joined g 5 3 := by\n  rcases out with h | h | h | h\n'+cases_block
    for i in cases:
        units,_,_,_=formula(SPLIT if i else PARENT,i or 2)
        target=TARGET+'.R1.H'+str(i) if i else TARGET
        mod,leaf=target.rsplit('.H',1)
        prop='OMA.R_'+mod.replace('.','_')+'.H'+leaf
        name=f'forCase{i}' if i else 'forParent'
        conjunction=' ∧ '.join(f'g {a} {b} {c} = {str(t).lower()}' for a,b,c,t in units[:2])
        extra=' ∧ '.join(f'g {a} {b} {c} = {str(t).lower()}' for a,b,c,t in units[2:])
        if extra:
            signature=f'({conjunction}) →\n      ({extra}) → Outcome g'
            inputs='base outer'
        else:
            signature=f'({conjunction}) → Outcome g'
            inputs='base'
        result+=f'theorem {name}\n    (solve : ∀ g : Coloring, Packet g →\n      {signature}) :\n    {prop} := by\n  intro g\n  dsimp only\n  intro hp no5 _ no6 {inputs}\n  exact resultOfOutcome hp no5 no6 (solve g hp {inputs})\n\n'
    return result+'end W386Bridge\n'


if __name__=='__main__':
    ref=REFERENCE.read_text()
    preamble=ref[ref.index('namespace W40Coloring'):ref.index('def End3')]+'end W40Coloring\n\n'
    module='OMAReductions.R_'+(TARGET+'.R1').replace('.','_')
    banner='/- The finite outcome uses consecutive triples. The following implications construct the finsets\n   required by Paulo Geyer’s canonical reductions, including both endpoint conditions. -/\n\n'
    (HERE/'RegisteredBridge.lean').write_text('import '+module+'\nimport Mathlib.Data.Finset.Card\nimport Mathlib.Order.Fin.Basic\n\n'+banner+preamble+bridge(range(4)))

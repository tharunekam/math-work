"""Generate the four sign cases whose conclusions will be proved together."""
import argparse,itertools,json
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
cfg=json.loads((Path(__file__).parent/'w116.json').read_text())
s=a.source.read_text();start=s.index('def H2 : Prop :=');stop=s.index('/-- Branch',start)
stmt=s[start:stop].strip()
source=cfg['module'];nspace=cfg['target'].replace('.H2','_H2_R1')
parts=['import '+source,'import Mathlib.Data.Finset.Card','import Mathlib.Order.Fin.Basic','',
'/-! The eight fixed signs and the joined-chain target are from @paulogeyer (PR #168637).',
'The four implications below specialize the signs of the consecutive triples on 10–12 and 13–15.',
'Their complete finite certificates accompany this reduction. -/','',f'namespace {nspace}','']
for i,(x,y) in enumerate(itertools.product(['false','true'],repeat=2),1):
  proposition=stmt.replace('def H2 :',f'def H{i} :').replace('  joined 4 4 ∨ joined 5 3',f'  (g 10 11 12 = {x} ∧ g 13 14 15 = {y}) →\n  joined 4 4 ∨ joined 5 3')
  parts+= [proposition,'']
parts += [f'theorem main : H1 → H2 → H3 → H4 → {cfg["target"]} := by',
'  intro h1 h2 h3 h4 g','  dsimp only',
'  intro hp ht5 hf5 hf6 hc hf hs',
'  cases hleft : g 10 11 12 <;> cases hright : g 13 14 15']
for i in range(1,5):parts.append(f'  · exact h{i} g hp ht5 hf5 hf6 hc hf hs ⟨hleft, hright⟩')
parts+=['',f'end {nspace}','']
a.out.mkdir(parents=True,exist_ok=True);(a.out/(cfg['problem']+'.R1.lean')).write_text('\n'.join(parts))

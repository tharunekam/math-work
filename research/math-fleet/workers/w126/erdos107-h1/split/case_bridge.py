"""Adapt W93's checked point/chain lemmas to the new four-way alternative."""
from pathlib import Path

def bridge(render,template,child,reduction,namespace):
    old=render.bridge(template,'H1')
    earlier=old[:old.index('theorem semanticToH1')]
    actual=reduction.read_text()
    left=actual.index('  let mono (t : Bool)')
    right=actual.index('  packet →',left)
    shared=actual[left:right]
    if actual.count(shared)!=2:raise ValueError('child config declarations differ')
    formula='mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3'
    expected=f'¬ ({formula}) → g 5 7 9 = true' if child=='H1' else f'g 5 7 9 = true → {formula}'
    if actual.count(expected)!=1:raise ValueError('registered child orientation changed')
    alt='def GeometricAlternative (g : Coloring) : Prop :=\n'+shared+'  '+formula+'\n\n'
    intro='''theorem geometricAlternative {g : Coloring} (hp : Packet g) (hx : Outcome g) : GeometricAlternative g := by
  dsimp only [GeometricAlternative]
  rcases hx with h | h | h | h
'''
    a=old.index('  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩');z=old.index('end W93Bridge',a)
    cases=old[a:z]
    cases=render.checked_change(cases,'    exact False.elim (no5 ⟨','    exact Or.inl ⟨')
    cases=render.checked_change(cases,'on5 hp ab bc cd de s1 s2 s3⟩)','on5 hp ab bc cd de s1 s2 s3⟩')
    cases=render.checked_change(cases,'    exact False.elim (no6 ⟨','    exact Or.inr (Or.inl ⟨')
    cases=render.checked_change(cases,'    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}', '    apply Or.inr\n    apply Or.inr\n    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}')
    cases=render.checked_change(cases,'    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}', '    apply Or.inr\n    apply Or.inr\n    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}')
    sign='false' if child=='H1' else 'true'
    closing=f"""
theorem OMA.solution : {namespace}.{child} := by
  intro g
  dsimp only
  intro hp base extra finalPremise
  obtain ⟨h0,h1,h2,h3,h4⟩ := base
  obtain ⟨h5,h6⟩ := extra
  have fromSign (h7 : g 5 7 9 = {sign}) : W93Bridge.GeometricAlternative g := by
    apply W93Bridge.geometricAlternative hp
    apply W93Geom.finiteOutcome g hp
    intro u hu
    simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
"""
    if child=='H1':
        closing+='''  cases eqn : g 5 7 9 with
  | false => exact False.elim (finalPremise (fromSign eqn))
  | true => rfl
'''
    else:closing+='  exact fromSign finalPremise\n'
    return earlier+alt+intro+cases+'end W93Bridge\n'+closing

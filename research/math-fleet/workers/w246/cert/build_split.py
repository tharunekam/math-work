"""Generate a geometric forcing lemma, its closure, and their complete proofs for W246."""
from pathlib import Path
import hashlib,json
import render
from encoder import TARGET as TARGET_ROOT, PINS as ORIGINAL
from split import with_cut,CUT
HERE=Path(__file__).resolve().parent
TARGET=TARGET_ROOT+'.R1'
NS='OMA.R_'+TARGET.replace('.','_')
PARENT=TARGET_ROOT.rsplit('.',1)[0]
TYPE='OMA.R_'+PARENT.replace('.','_')+'.H2'
OUTCOME='mono true 5 ∨ mono false 6 ∨ joined 4 4 ∨ joined 5 3'
COLOR='g '+' '.join(map(str,CUT))
canonical=(HERE/'canonical-reduction.lean').read_text()
statement=canonical.split('def H2 : Prop :=\n',1)[1].split('\n\n',1)[0]
lets,hyp=statement.split('  packet →',1)
signs=hyp.split('\n',1)[1].rsplit('\n',1)[0]
assert signs.count('g ')==8 and signs.endswith('→')
premises=lets+'  packet →\n'+signs+'\n'
reduction=f'''import OMAReductions.R_{PARENT.replace('.','_')}

-- Reduction {TARGET} of step {TARGET_ROOT}
-- Credit: @tharunekam. Parent reduction by Paulo Geyer (PR 168663).

/-!
In an ordered coloring satisfying the eight prescribed signs, absence of the
four extremal configurations forces the orientation at (6, 8, 10). The second
lemma exhibits a configuration when that orientation is positive.
-/

namespace {NS}

/-- A counterexample would force the orientation of (6, 8, 10) to be positive. -/
def H1 : Prop :=
{premises}  ¬ ({OUTCOME}) → {COLOR} = true

/-- A positive orientation of (6, 8, 10) forces one of the four configurations. -/
def H2 : Prop :=
{premises}  {COLOR} = true → {OUTCOME}

theorem main : H1 → H2 → {TYPE} := by
  intro force close g
  dsimp only
  intro packet noPos _ noNeg central outer last
  by_contra noneJoined
  have exclude : ¬ _ := fun config => Or.elim config noPos
    (fun rest => Or.elim rest noNeg noneJoined)
  exact exclude (close g packet central outer last (force g packet central outer last exclude))

end {NS}
'''
dest=HERE/'split'
for folder in ['reductions','proofs']:(dest/folder).mkdir(parents=True,exist_ok=True)
(dest/'reductions'/(TARGET+'.lean')).write_text(reduction)
oldbridge=render.bridge
def child_bridge(template,child):
    direct=oldbridge(template)
    head=direct[:direct.index('theorem semanticToW246')]
    cases=direct[direct.index('  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,s1,s2,s3⟩'):direct.index('end W93Bridge')]
    expected=[
        ('    exact False.elim (no5 ⟨','    exact Or.inl ⟨'),
        ('on5 hp ab bc cd de s1 s2 s3⟩)','on5 hp ab bc cd de s1 s2 s3⟩'),
        ('    exact False.elim (no6 ⟨','    exact Or.inr (Or.inl ⟨'),
        ('    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}','    apply Or.inr\n    apply Or.inr\n    apply Or.inl\n    refine ⟨a,b,{a,u,v,b}'),
        ('    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}','    apply Or.inr\n    apply Or.inr\n    apply Or.inr\n    refine ⟨a,b,{a,u,v,w,b}')]
    for a,b in expected:
        assert cases.count(a)==1,a
        cases=cases.replace(a,b)
    local=lets[lets.index('  let mono (t : Bool)'):]
    sign='false' if child=='H1' else 'true'
    return head+f'''def GeometricAlternative (g : Coloring) : Prop :=
{local}  {OUTCOME}

theorem geometricAlternative {{g : Coloring}} (hp : Packet g) (hx : Outcome g) : GeometricAlternative g := by
  dsimp only [GeometricAlternative]
  rcases hx with h | h | h | h
'''+cases+f'''end W93Bridge

theorem OMA.solution : {NS}.{child} := by
  intro g
  dsimp only
  intro hp central outer last finalPremise
  obtain ⟨h0,h1,h2,h3⟩ := central
  obtain ⟨h4,h5⟩ := outer
  obtain ⟨h6,h7⟩ := last
  have fromSign (h8 : {COLOR} = {sign}) : W93Bridge.GeometricAlternative g := by
    apply W93Bridge.geometricAlternative hp
    apply W93Geom.finiteOutcome g hp
    intro u hu
    simp only [W93Geom.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
'''+(f'''  cases eqn : {COLOR} with
  | false => exact False.elim (finalPremise (fromSign eqn))
  | true => rfl
''' if child=='H1' else '  exact fromSign finalPremise\n')
for child in ['H1','H2']:
    positive=(child=='H2')
    render.instance=lambda p:with_cut(p,positive)
    render.PARENT=TARGET.replace('.','_')
    render.TYPE=NS+'.'+child
    render.TARGET=TARGET+'.'+child
    render.PINS=(*ORIGINAL,(*CUT,positive))
    # The canonical bridge verifies the original eight signs, while the new
    # ninth unit is established from the case assumption by the closing proof.
    def make_bridge(template):
        render.PINS=ORIGINAL
        try: return child_bridge(template,child)
        finally:render.PINS=(*ORIGINAL,(*CUT,positive))
    render.bridge=make_bridge
    output=dest/'proofs'/(render.TARGET+'.lean')
    receipt=render.render(HERE/(child+'.lrat.gz'),output)
    src=output.read_text().replace('W246 specializes the eight prescribed orientations and supplies a new certificate.',
        'W246 proves the case for the '+('positive' if positive else 'negative')+' orientation at (6, 8, 10) under the eight prescribed signs.')
    output.write_text(src)
    receipt['source_bytes']=len(src.encode())
    receipt['source_sha256']=hashlib.sha256(src.encode()).hexdigest()
    (dest/(child+'.json')).write_text(json.dumps(receipt,indent=2)+'\n')
    print(child,receipt['source_bytes'],receipt['source_sha256'],flush=True)

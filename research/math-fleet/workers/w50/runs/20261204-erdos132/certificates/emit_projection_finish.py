"""Emit six fixed induced-subgraph inclusions and their nine-site classification transfer."""
from pathlib import Path

ns='Erdos132.Coverage.ProjectionFinish'
lines=['module','public import ProjectionTarget','public import TriangleOutcomes','public section',
       f'namespace {ns}','open Erdos132.Coverage Erdos132.Coverage.ProfileOrbit Erdos132.Coverage.TriangleJoin',
       'open Erdos132.Coverage.ProjectionCell Erdos132.Coverage.ProjectionCovered',
       'open Erdos132.Coverage.Catalogue Erdos132.Coverage.ReducedExcluded',
       'set_option maxHeartbeats 1000000',
       '@[expose] def ambient (parent : Nat) (t : Triple) : Graph 9 :=',
       '  ProfileGraph.graph (t:=3) (by decide) parent id (TriangleOutcomes.incoming t) (TriangleOutcomes.cross t)',
       '@[expose] def singleSite (a : Fin 3) (i : Fin 7) : Fin 9 :=',
       '  ⟨if i.val<6 then i.val else 6+a.val,by split <;> omega⟩',
       '@[expose] def pairSite (a b : Fin 3) (i : Fin 8) : Fin 9 :=',
       '  ⟨if i.val<6 then i.val else if i.val=6 then 6+a.val else 6+b.val,by split <;> first | omega | split <;> omega⟩']
for coords in [(0,),(1,),(2,),(0,1),(0,2),(1,2)]:
    xs='xyz';m=6+len(coords);key=''.join(xs[i] for i in coords)
    if len(coords)==1:
        ext=f'false parent 0 t.{key}.val 0';site=f'singleSite {coords[0]}'
    else:
        a,b=coords;ext=f'true parent t.{xs[a]}.val t.{xs[b]}.val t.{key}';site=f'pairSite {a} {b}'
    lines += [f'theorem embed_{key} (parent : Nat) (t : Triple) :',
              f'    Embeds (graph (extensions {ext})) (ambient parent t) := by',
              f'  change @Embeds {m} 9 (graph (extensions {ext})) (ambient parent t)',
              f'  refine ⟨{site},id,?_,fun _ _ h => h,?_⟩',
              f'  · exact (by decide : ∀ i j : Fin {m}, ({site}) i=({site}) j → i=j)',
              '  · intro i j ne',
              '    have hi : '+' ∨ '.join(f'i={i}' for i in range(m))+' := by omega',
              '    have hj : '+' ∨ '.join(f'j={i}' for i in range(m))+' := by omega',
              '    rcases hi with '+' | '.join(['rfl']*m)+' <;> rcases hj with '+' | '.join(['rfl']*m),
              '    all_goals first | rfl | exact (ne rfl).elim']
lines += ['@[expose] def Classified (G : Graph 9) : Prop :=',
          '  ∃ j : Id, (excluded j=true ∨ (kept j=true ∧ sites j=9)) ∧ Embeds (model (sites j) (codes j)) G',
          'theorem of_forbidden {G : Graph 9} (h : Forbidden G) : Classified G := by',
          '  obtain ⟨j,ex,sub⟩ := h','  exact ⟨j,Or.inl ex,sub⟩',
          'theorem classify (parent : Nat) (profiles : List Profile) (adjacency : Adjacency) (words : List Nat)',
          '    (singles : ∀ y : Profile, y∈profiles ∨ Forbidden (graph (extensions false parent 0 y.val 0)))',
          '    (pairs : ∀ x y : Profile, ∀ c : Fin 4, x∈profiles → y∈profiles →',
          '      ⟨y,c⟩∈adjacency x ∨ Forbidden (graph (extensions true parent x.val y.val c)))',
          '    (valid : TriangleJoin.verifyList (TriangleOutcomes.check parent excluded)',
          '      (triangles profiles adjacency) words=true) (t : Triple) : Classified (ambient parent t) := by']
for k in 'xyz':
    lines += [f'  rcases singles t.{k} with {k} | bad',f'  case inr => exact of_forbidden (lift_forbidden bad (embed_{k} parent t))']
for a,b in [('x','y'),('x','z'),('y','z')]:
    k=a+b;lines += [f'  rcases pairs t.{a} t.{b} t.{k} {a} {b} with {k} | bad',
                    f'  case inr => exact of_forbidden (lift_forbidden bad (embed_{k} parent t))']
lines += ['  obtain ⟨w,kind,verified⟩ := TriangleOutcomes.classify profiles adjacency parent excluded words',
          '    valid t x ⟨xy,xz,yz⟩', '  exact ⟨_,kind,embeds_of_full verified⟩',
          f'end {ns}',f'#print axioms {ns}.classify']
Path(__file__).with_name('ProjectionFinish.lean').write_text('\n'.join(lines)+'\n')

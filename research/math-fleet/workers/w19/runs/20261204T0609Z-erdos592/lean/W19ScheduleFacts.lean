/- SPDX-License-Identifier: Apache-2.0 -/
import W19CanonicalSchedule
import W19PrunedGeometry
namespace W19ScheduleFacts
open W19FreedomProgram W19EmissionBlocks W19FourLevelExtraction W19PhysicalPair
open W19DecoratedEmission W19CanonicalSchedule W19PrunedGeometry

def tag (l : Leaf) : ℕ × Bool := (l.2.val+1,l.1.2)

theorem tags_of_zip (ts : List Token) (gs : List ℕ) (h : ∀ g ∈ gs, 1 ≤ g ∧ g ≤ 4) :
    (ts.zip (gs.map code)).map tag = tagged gs ts := by
  induction ts generalizing gs with
  | nil => cases gs <;> rfl
  | cons t ts ih =>
    cases gs with
    | nil => rfl
    | cons g gs =>
      have hg := h g List.mem_cons_self
      simp only [List.map_cons,List.zip_cons_cons,tag,tagged,decode_code hg.1 hg.2]
      exact congrArg ((g,t.2) :: ·) (ih gs (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem pieces {height x y} (s : Scheduled height x y) :
    ∃ A B T, s.ds=A::B::T ∧ erase A = (false,s.p.u) ∧ erase B = (true,s.p.z) ∧
       T.map erase = s.p.gs ∧ ∀ d∈T, Controlled (erase d) := by
  obtain ⟨a,l,he,ha,hl⟩ := List.map_eq_cons_iff.mp s.erase_eq
  obtain ⟨b,T,hr,hb,ht⟩ := List.map_eq_cons_iff.mp hl
  refine ⟨a,b,T,he.trans (congrArg (a::·) hr),ha,hb,ht,?_⟩
  intro d hd
  apply s.p.controlled
  rw [← ht]
  exact List.mem_map_of_mem hd

theorem owners {height x y} (s : Scheduled height x y) :
    s.ds.map Prod.fst = false :: true :: shape 5 := by
  have h := congrArg (List.map Prod.fst) s.erase_eq
  simpa [erase,rawBlocks,List.map_map,Function.comp_def,s.p.sides] using h

theorem nonempty {height x y} (s : Scheduled height x y) : ∀ d∈s.ds, d.2 ≠ [] := by
  obtain ⟨A,B,T,hds,ha,hb,_,hT⟩ := pieces s
  have hini (d : Decor) (h : Initial (erase d)) : d.2 ≠ [] := by
    obtain ⟨l,k,r,hr⟩ := h
    intro eq
    simp [erase,eq] at hr
  have hcon (d : Decor) (h : Controlled (erase d)) : d.2 ≠ [] := by
    obtain ⟨k,r,hr⟩ := h
    intro eq
    simp [erase,eq] at hr
  intro d hd
  rw [hds] at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hini _ (ha.symm ▸ s.p.firstA)
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hini _ (hb.symm ▸ s.p.firstB)
  exact hcon _ (hT d hd)
end W19ScheduleFacts

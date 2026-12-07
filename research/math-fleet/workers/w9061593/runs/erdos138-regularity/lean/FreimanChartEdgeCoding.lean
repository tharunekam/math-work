import DifferenceLiftLaw
import Mathlib.Combinatorics.Additive.RuzsaCovering

namespace E138Regularity.Higher
open Finset
open scoped BigOperators Pointwise
open Classical

private theorem finite_cyclic_telescope {p:ℕ} [NeZero p] {H:Type*} [AddCommGroup H]
    (F:ZMod p→H) (m:ℕ) :
    F (m:ZMod p)-F 0=∑ n∈range m, (F ((n:ZMod p)+1)-F (n:ZMod p)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih,Nat.cast_succ]
    abel

/-- A Ruzsa cover labels each point by a translate of S−S. Equal successive
label pairs give equal output steps for every Freiman-four map. Its restriction
to S is determined by one offset and at most |I|² edge values. -/
theorem freiman_chart_edge_code {p:ℕ} [Fact p.Prime] {H:Type*} [AddCommGroup H]
    {I:Type*} (S:Finset (ZMod p)) (o:ZMod p) (ho:o∈S) (c:I→ZMod p) (label:ZMod p→I)
    (inside:∀ x,x-c (label x)∈S-S) (base:∀ x∈S-S,c (label x)=0)
    (f:ZMod p→H) (law:IsAddFreimanHom 4 (S:Set (ZMod p)) Set.univ f) :
    ∃ edge:I×I→H, ∀ x∈S, f x=f o+
      ∑ n∈range (x-o).val,edge (label (n:ZMod p),label ((n:ZMod p)+1)) := by
  classical
  obtain ⟨g,glaw,spec⟩ := freiman_difference_lift S f 2 (by decide) law
  let t (x:ZMod p) := x-c (label x)
  let F (x:ZMod p) := g (t x)
  let e (x:ZMod p) := (label x,label (x+1))
  have same (x y:ZMod p) (eq:e x=e y) : F (x+1)-F x=F (y+1)-F y := by
    have l₀ : label x=label y := congrArg Prod.fst eq
    have l₁ : label (x+1)=label (y+1) := congrArg Prod.snd eq
    have inputs : t (x+1)+t y=t (y+1)+t x := by dsimp [t];rw [l₀,l₁];abel
    exact sub_eq_sub_iff_add_eq_add.mpr ((isAddFreimanHom_two.mp glaw).2
      _ (inside _) _ (inside _) _ (inside _) _ (inside _) inputs)
  let edge (ij:I×I) : H := if hit:∃x,e x=ij then
    F (Classical.choose hit+1)-F (Classical.choose hit) else 0
  have atEdge (x:ZMod p) : edge (e x)=F (x+1)-F x := by
    have hit : ∃ y,e y=e x := ⟨x,rfl⟩
    rw [edge,dif_pos hit]
    exact same _ _ (Classical.choose_spec hit)
  have g0:g 0=0 := by simpa using spec o ho o ho
  have zT:(0:ZMod p)∈S-S := by simpa using Finset.sub_mem_sub ho ho
  have F0:F 0=0 := by simp [F,t,base 0 zT,g0]
  refine ⟨edge,?_⟩
  intro x hx
  have kT:x-o∈S-S := Finset.sub_mem_sub hx ho
  have Fx:F (x-o)=f x-f o := by simpa only [F,t,base _ kT,sub_zero] using spec x hx o ho
  have telesc := finite_cyclic_telescope F (x-o).val
  rw [ZMod.natCast_zmod_val,F0,sub_zero,Fx] at telesc
  calc
    f x = f o+(f x-f o) := by abel
    _ = _ := by rw [telesc];congr 1;exact Finset.sum_congr rfl (fun n _=>(atEdge (n:ZMod p)).symm)

/-- The same code works for all restrictions, so the set of distinct scalar
maps on the original domain has at most p^(1+|I|²) elements. -/
theorem card_freiman_chart_laws {p:ℕ} [Fact p.Prime] {I:Type*} [Fintype I]
    (S:Finset (ZMod p)) (o:ZMod p) (ho:o∈S) (c:I→ZMod p) (label:ZMod p→I)
    (inside:∀ x,x-c (label x)∈S-S) (base:∀ x∈S-S,c (label x)=0)
    (maps:Finset (S→ZMod p))
    (extend:∀ u∈maps, ∃ f:ZMod p→ZMod p,
      IsAddFreimanHom 4 (S:Set (ZMod p)) Set.univ f ∧ ∀ x:S,u x=f x) :
    maps.card≤p^(Fintype.card I*Fintype.card I+1) := by
  classical
  let eval (code:ZMod p×(I×I→ZMod p)) (x:S) := code.1+
    ∑ n∈range (x.val-o).val,code.2 (label (n:ZMod p),label ((n:ZMod p)+1))
  have sub:maps⊆(univ:Finset (ZMod p×(I×I→ZMod p))).image eval := by
    intro u hu
    obtain ⟨f,law,agree⟩:=extend u hu
    obtain ⟨edge,h⟩:=freiman_chart_edge_code S o ho c label inside base f law
    refine Finset.mem_image.mpr ⟨(f o,edge),mem_univ _,?_⟩
    funext x
    exact (h x x.property).symm.trans (agree x).symm
  calc
    _ ≤ ((univ:Finset (ZMod p×(I×I→ZMod p))).image eval).card := Finset.card_le_card sub
    _ ≤ (univ:Finset (ZMod p×(I×I→ZMod p))).card := Finset.card_image_le
    _ = _ := by simp [Fintype.card_prod,Fintype.card_fun,ZMod.card,pow_succ,Nat.mul_comm]

end E138Regularity.Higher
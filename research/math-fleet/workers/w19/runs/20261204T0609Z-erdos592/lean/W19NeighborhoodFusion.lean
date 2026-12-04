import W19NeighborhoodPruning

/-! On one full thinned copy, every ambient vertex has all its neighbors
bounded in the order. The bound depends on the vertex. -/
namespace W19NeighborhoodPruning
open Ordinal Set
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]

theorem bounded_prefix_small (z : V) : typeLT (Set.Iic z) < typeLT V := by
  obtain ⟨y,hy⟩ := exists_gt z
  let incl (x : Set.Iic z) : Set.Iio y := ⟨x.val, x.property.trans_lt hy⟩
  have h := monoBound incl (fun _ _ hh => hh)
  rw [Ordinal.type_Iio_lt] at h
  exact h.trans_lt (typein_lt_type _ _)

omit [NoMaxOrder V] in
theorem block_cut {θ : Ordinal.{u}} (T : Set V) (hT : θ < typeLT T) :
    ∃ y ∈ T, θ ≤ typeLT (T ∩ Set.Iio y : Set V) := by
  obtain ⟨q,hq⟩ := typein_surj ((· < ·) : T → T → Prop) hT
  let f (x : Set.Iio q) : (T ∩ Set.Iio q.val : Set V) := ⟨x.val.val,x.val.property,x.property⟩
  have hh := monoBound f (fun _ _ h => h)
  rw [Ordinal.type_Iio_lt, hq] at hh
  exact ⟨q.val,q.property,hh⟩

theorem locally_bounded_full_copy [Countable V] [Nonempty V] {a : Ordinal.{u}}
    (hV : typeLT V = ω^a) (g : SimpleGraph V) (htri : g.CliqueFree 3)
    (hn : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ ω^a)
    (S : Set V) (hS : typeLT S = ω^a) :
    ∃ W ⊆ S, typeLT W = ω^a ∧
      ∀ v : V, ∃ z ∈ W, ∀ y ∈ W, z < y → ¬g.Adj v y := by
  classical
  obtain ⟨v,vs⟩ := exists_surjective_nat V
  let θ (n : Nat) := typein ((· < ·) : V → V → Prop) (v n)
  let R (n : Nat) (z : V) : Set V := avoid g S v n \ Set.Iic z
  have rFull (n : Nat) (z : V) : typeLT (R n z) = ω^a :=
    full_avoid_above hV g htri hn S hS v n z ((bounded_prefix_small z).trans_eq hV)
  have next (n : Nat) (z : V) : ∃ z' : V, z < z' ∧ θ n ≤ typeLT (R n z ∩ Set.Iio z' : Set V) := by
    have ht : θ n < typeLT (R n z) := by
      rw [rFull,← hV]
      exact typein_lt_type _ _
    obtain ⟨w, hw, hθ⟩ := block_cut (R n z) ht
    exact ⟨w, lt_of_not_ge hw.2, hθ⟩
  choose rise hlt hmass using next
  let cut : Nat → V := Nat.rec (v 0) (fun n z => rise n z)
  have asc : StrictMono cut := strictMono_nat_of_lt_succ (fun n => hlt n (cut n))
  let B (n : Nat) := R n (cut n) ∩ Set.Iio (cut (n+1))
  let W := ⋃ n, B n
  have blockLe (n : Nat) : θ n ≤ typeLT W := by
    have hm : θ n ≤ typeLT (B n) := hmass n (cut n)
    let emb (x : B n) : W := ⟨x.val,Set.mem_iUnion.mpr ⟨n,x.property⟩⟩
    exact hm.trans (monoBound emb (fun _ _ h => h))
  have full : typeLT W = ω^a := by
    apply le_antisymm ((type_set_le W).trans hV.le)
    by_contra! low
    obtain ⟨w,hw⟩ := typein_surj ((· < ·) : V → V → Prop) (low.trans_eq hV.symm)
    obtain ⟨w',hw'⟩ := exists_gt w
    obtain ⟨i,he⟩ := vs w'
    have hθ : typein ((· < ·) : V → V → Prop) w' ≤ typeLT W := by
      simpa only [θ,he] using blockLe i
    exact (not_lt_of_ge hθ) (hw ▸ (typein_lt_typein _).mpr hw')
  have subsetS : W ⊆ S := by
    intro x hx
    obtain ⟨n,hnx⟩ := Set.mem_iUnion.mp hx
    exact ((mem_avoid g S v n x).mp hnx.1.1).1
  refine ⟨W, subsetS, full, ?_⟩
  intro p
  obtain ⟨n,rfl⟩ := vs p
  have above : ∃ z ∈ W, cut (n+1) < z := by
    by_contra! h
    let f (x : W) : Set.Iic (cut (n+1)) := ⟨x.val,h x.val x.property⟩
    have hb := (monoBound f (fun _ _ h => h)).trans_lt (bounded_prefix_small _)
    rw [full,hV] at hb
    exact lt_irrefl _ hb
  obtain ⟨z,hz,hz'⟩ := above
  refine ⟨z,hz,?_⟩
  intro y hy hzy
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
  have hnk : n < k := by
    by_contra! h
    have hb : y < cut (k+1) := hk.2
    have hc : cut (k+1) ≤ cut (n+1) := asc.monotone (Nat.succ_le_succ h)
    exact lt_irrefl _ ((hz'.trans hzy).trans_le (hb.le.trans hc))
  exact ((mem_avoid g S v k y).mp hk.1.1).2 n hnk

end W19NeighborhoodPruning

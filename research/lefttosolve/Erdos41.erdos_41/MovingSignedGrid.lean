module
prelude
public import Init
public import FrontierCachedGrid

@[expose] public section
namespace Erdos41.MovingSignedGrid
open FrontierSignedTable FrontierCachedGrid

private theorem reflected_shift (m δ : Nat) (v : List Nat) (bounded : ∀a∈v,a≤m) :
    (v.map ((m+δ)-·)).sum=(v.map (m-·)).sum+v.length*δ := by
  induction v with
  | nil => simp
  | cons a vs ih =>
    have h := ih (fun z hz => bounded z (List.mem_cons_of_mem _ hz))
    have hm := bounded a (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

private theorem bool_eq {a b : Bool} (h : a=true ↔ b=true) : a=b := by
  cases a <;> cases b <;> simp_all

/-- Raising the reflection origin by δ shifts the entire coefficient with
j negative sites by jδ bits. This covers negative physical displacements,
including the low portion that a nonnegative-difference theorem omits. -/
theorem table_shift (r : List Nat) (m δ i j : Nat) (bound : ∀a∈r,a≤m) :
    table (m+δ) r i j=(table m r i j) <<< (j*δ) := by
  apply Nat.eq_of_testBit_eq
  intro t
  apply bool_eq
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true_iff]
  constructor
  · intro hb
    obtain ⟨u,v,hu,hv,lu,lv,eq⟩ := (table_iff _ _ _ _ _).mp hb
    have shift := reflected_shift m δ v (fun a ha => bound a (hv a ha))
    rw [lv] at shift
    refine ⟨decide_eq_true (by omega), (table_iff _ _ _ _ _).mpr ⟨u,v,hu,hv,lu,lv,?_⟩⟩
    omega
  · rintro ⟨ht,hb⟩
    have hh := of_decide_eq_true ht
    obtain ⟨u,v,hu,hv,lu,lv,eq⟩ := (table_iff _ _ _ _ _).mp hb
    have shift := reflected_shift m δ v (fun a ha => bound a (hv a ha))
    rw [lv] at shift
    exact (table_iff _ _ _ _ _).mpr ⟨u,v,hu,hv,lu,lv,by omega⟩

def recenter (s : Grid) (δ : Nat) : Grid :=
  ⟨s.a00 <<< (0*δ),s.a01 <<< (1*δ),s.a02 <<< (2*δ),
   s.a10 <<< (0*δ),s.a11 <<< (1*δ),s.a12 <<< (2*δ),
   s.a20 <<< (0*δ),s.a21 <<< (1*δ),s.a22 <<< (2*δ),
   s.a30 <<< (0*δ),s.a31 <<< (1*δ),s.a32 <<< (2*δ)⟩

private theorem get_recenter (s : Grid) (δ i j : Nat) (hi : i≤3) (hj : j≤2) :
    get (recenter s δ) i j=get s i j <<< (j*δ) := by
  have ip : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  have jp : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases ip with rfl|rfl|rfl|rfl <;> rcases jp with rfl|rfl|rfl <;> rfl

theorem recenter_matches (s : Grid) (r : List Nat) (m δ : Nat)
    (valid : Matches s m r) (bound : ∀a∈r,a≤m) :
    Matches (recenter s δ) (m+δ) r := by
  intro i j hi hj
  rw [get_recenter _ _ _ _ hi hj,valid _ _ hi hj,table_shift r m δ i j bound]

/-- Extend using the new maximum itself as the origin. Its negative copy
then has bit displacement zero, so the step needs no large endpoint shift. -/
def advance (s : Grid) (m x : Nat) : Grid := step (recenter s (x-m)) x 0

theorem advance_matches (s : Grid) (r : List Nat) (m x : Nat) (mx : m≤x)
    (valid : Matches s m r) (bound : ∀a∈r,a≤m) :
    Matches (advance s m x) x (x::r) := by
  have rebased := recenter_matches s r m (x-m) valid bound
  rw [show m+(x-m)=x by omega] at rebased
  simpa only [advance,Nat.sub_self] using step_matches (recenter s (x-m)) x x r rebased

end Erdos41.MovingSignedGrid
#print axioms Erdos41.MovingSignedGrid.table_shift
#print axioms Erdos41.MovingSignedGrid.advance_matches

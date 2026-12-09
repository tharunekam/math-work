module
prelude
public import ListTripleBridge
public import Init.Data.Nat.Div.Basic
public import Init.Data.List.Pairwise

@[expose] public section
namespace Erdos41.DigitExteriorPacking
open ListTripleBridge

/-- A fixed strictly positive discrepancy has at most g distinct lower endpoints. -/
def GapMultiplicity (P : Nat → Prop) (g : Nat) : Prop :=
  ∀ d : Nat, 0<d → ∀ starts : List Nat, starts.Nodup →
    (∀ s∈starts,P s ∧ P (s+d)) → starts.length≤g

theorem gap_one {P : Nat → Prop} (B : Unique P) : GapMultiplicity P 1 := by
  intro d positive starts clean supported
  cases starts with
  | nil => exact Nat.zero_le _
  | cons a tail =>
    cases tail with
    | nil => exact Nat.le_refl 1
    | cons b more =>
      have ha := supported a (List.Mem.head _)
      have hb := supported b (List.Mem.tail _ (.head _))
      have same := rectangle B a b 0 d
        (by simpa only [Nat.add_zero] using ha.1) ha.2
        (by simpa only [Nat.add_zero] using hb.1) hb.2
      have eq : a=b := by omega
      have repeated : a∈b::more := by rw [eq]; exact .head _
      exact False.elim ((List.nodup_cons.mp clean).1 repeated)

abbrev Exterior := Nat × Nat

/-- M is the radix power occupied by the interior, T the radix power of the suffix.
The pair stores the numerical highPart and suffix. -/
def outside (M T : Nat) (r : Exterior) : Nat := r.2+(r.1*M)*T

def insertWord (M T z : Nat) (r : Exterior) : Nat := outside M T r+z*T

/-- Lower and upper fillings transmit a single positive gap for every exterior. -/
theorem transmitted (M T lo hi : Nat) (ord : lo≤hi) (r : Exterior) :
    insertWord M T hi r = insertWord M T lo r+(hi-lo)*T := by
  have add : lo+(hi-lo)=hi := by omega
  have scale := congrArg (fun z : Nat => z*T) add
  change (lo+(hi-lo))*T=hi*T at scale
  rw [Nat.add_mul] at scale
  unfold insertWord
  omega

theorem exterior_injective (M T : Nat) (hm : 0<M) (ht : 0<T) {r s : Exterior}
    (hr : r.2<T) (hs : s.2<T) (same : outside M T r=outside M T s) : r=s := by
  have suffix := congrArg (fun n : Nat => n%T) same
  change (r.2+(r.1*M)*T)%T=(s.2+(s.1*M)*T)%T at suffix
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hs] at suffix
  have highPart := congrArg (fun n : Nat => n/T) same
  change (r.2+(r.1*M)*T)/T=(s.2+(s.1*M)*T)/T at highPart
  rw [Nat.add_mul_div_right _ _ ht,Nat.add_mul_div_right _ _ ht,
    Nat.div_eq_of_lt hr,Nat.div_eq_of_lt hs,Nat.zero_add,Nat.zero_add] at highPart
  exact Prod.ext (Nat.eq_of_mul_eq_mul_right hm highPart) suffix

/-- All exteriors which accept both distinct interior words share a single fixed-gap
budget, even if their highPart lengths vary. -/
theorem exterior_budget {P : Nat → Prop} {g : Nat} (bound : GapMultiplicity P g)
    (M T lo hi : Nat) (hm : 0<M) (ht : 0<T) (ord : lo<hi)
    (rows : List Exterior) (distinct : rows.Nodup)
    (viable : ∀ r∈rows,r.2<T ∧ P (insertWord M T lo r) ∧ P (insertWord M T hi r)) :
    rows.length≤g := by
  let start := insertWord M T lo
  have distinctStarts : (rows.map start).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs ne e
    change outside M T r+lo*T=outside M T s+lo*T at e
    exact ne (exterior_injective M T hm ht (viable r hr).1 (viable s hs).1 (by omega))
  have pos : 0<(hi-lo)*T := Nat.mul_pos (by omega) ht
  have counted := bound ((hi-lo)*T) pos (rows.map start) distinctStarts (by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hy
    have ok := viable r hr
    refine ⟨ok.2.1,?_⟩
    change P (insertWord M T lo r+(hi-lo)*T)
    rw [←transmitted M T lo hi (Nat.le_of_lt ord) r]
    exact ok.2.2)
  simpa only [List.length_map] using counted

theorem B3_exteriors {P : Nat → Prop} (B : Unique P)
    (M T lo hi : Nat) (hm : 0<M) (ht : 0<T) (ord : lo<hi)
    (rows : List Exterior) (distinct : rows.Nodup)
    (viable : ∀ r∈rows,r.2<T ∧ P (insertWord M T lo r) ∧ P (insertWord M T hi r)) :
    rows.length≤1 :=
  exterior_budget (gap_one B) M T lo hi hm ht ord rows distinct viable

end Erdos41.DigitExteriorPacking
#print axioms Erdos41.DigitExteriorPacking.gap_one
#print axioms Erdos41.DigitExteriorPacking.transmitted
#print axioms Erdos41.DigitExteriorPacking.exterior_injective
#print axioms Erdos41.DigitExteriorPacking.exterior_budget
#print axioms Erdos41.DigitExteriorPacking.B3_exteriors

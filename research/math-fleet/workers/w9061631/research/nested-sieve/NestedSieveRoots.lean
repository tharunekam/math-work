import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! The two disjoint local residue families behind the stretched-exponential
sieve for the registered Sierpiński R2 common-divisor hypothesis. -/

namespace SierpinskiNestedSieve

/-- The first half of the registered universal exclusion suffices. -/
def free (n : ℕ) : Prop := ∀ u d : ℕ, 0<u → 0<d → d∣u*n+1 → ¬5*u∣d+1

def registered (n : ℕ) : Prop := ∀ u d : ℕ, 0<u → 0<d → d∣u*n+1 →
  ¬(5*u∣d+1 ∨ 5*u∣n+d)

theorem registered_free {n : ℕ} (h : registered n) : free n :=
  fun u d hu hd fit bad => h u d hu hd fit (Or.inl bad)

/-- When q+1=5sv, the multipliers s and v produce two local exclusions. -/
theorem paired_exclusions {n q s v : ℕ} (h : free n)
    (hq : 0<q) (hs : 0<s) (hv : 0<v) (eqn : q+1=5*s*v) :
    (¬ q∣s*n+1) ∧ (¬ q∣n+5*s) := by
  constructor
  · intro fit
    exact h s q hs hq fit ⟨v,eqn⟩
  · intro fit
    have sum : q∣(v*n+1)+q := by
      have t := dvd_mul_of_dvd_right fit v
      have same : v*(n+5*s)=(v*n+1)+q := by nlinarith only [eqn]
      rwa [same] at t
    have fit' : q∣v*n+1 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr sum
    exact h v q hv hq fit' ⟨s,by nlinarith only [eqn]⟩

private theorem small_cast {a b q : ℕ} (ha : a<q) (hb : b<q)
    (same : (a:ZMod q)=(b:ZMod q)) : a=b := by
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using
    (ZMod.natCast_eq_natCast_iff' a b q).mp same

private theorem nonzero_cast {s q : ℕ} (pos : 0<s) (lt : s<q) : (s:ZMod q)≠0 := by
  intro zero
  have dvd := (ZMod.natCast_eq_zero_iff s q).mp zero
  exact (not_lt_of_ge (Nat.le_of_dvd pos dvd)) lt

private theorem bounds {s S q : ℕ} (pos : 0<s) (small : s≤S) (cap : 5*S^2<q) :
    s<q ∧ 5*s<q := by
  have spos : 1≤S := by omega
  have square : S≤S*S := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left S spos
  constructor <;> nlinarith only [pos,small,cap,square]

noncomputable def root (q s : ℕ) [Fact q.Prime] (swapped : Bool) : ZMod q :=
  if swapped then -(5*(s:ZMod q)) else -(s:ZMod q)⁻¹

private theorem distinct_types {q S s t : ℕ} [Fact q.Prime]
    (sp : 0<s) (tp : 0<t) (hs : s≤S) (ht : t≤S) (cap : 5*S^2<q) :
    root q s false ≠ root q t true := by
  intro same
  have eqn : (s:ZMod q)⁻¹=5*(t:ZMod q) := by simpa [root] using congrArg Neg.neg same
  have nn := nonzero_cast sp (bounds sp hs cap).1
  have modular : ((5*s*t:ℕ):ZMod q)=1 := by
    push_cast
    calc
      5*(s:ZMod q)*t = (s:ZMod q)*(5*t) := by ring
      _ = _ := by rw [←eqn,mul_inv_cancel₀ nn]
  have st := Nat.mul_le_mul hs ht
  have lim : 5*s*t<q := by nlinarith only [st,cap]
  have one := small_cast lim (Fact.out : q.Prime).one_lt
    (by simpa only [Nat.cast_one] using modular)
  have stpos := Nat.mul_pos sp tp
  nlinarith only [one,stpos]

def indices (q S : ℕ) : Finset ℕ :=
  (Finset.Icc 1 S).filter (fun s => 5*s∣q+1)

noncomputable def residues (q S : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  ((indices q S) ×ˢ (Finset.univ : Finset Bool)).image (fun a => root q a.1 a.2)

private theorem root_pair_injective {q S : ℕ} [Fact q.Prime] (cap : 5*S^2<q)
    {s t : ℕ} (hs : s∈indices q S) (ht : t∈indices q S) {a b : Bool}
    (same : root q s a=root q t b) : (s,a)=(t,b) := by
  have srange := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
  have trange := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  have sp : 0<s := srange.1
  have tp : 0<t := trange.1
  have sb := bounds sp srange.2 cap
  have tb := bounds tp trange.2 cap
  cases a <;> cases b
  · have eqn : (s:ZMod q)=(t:ZMod q) := by
      simpa [root] using congrArg (fun z : ZMod q => (-z)⁻¹) same
    exact Prod.ext (small_cast sb.1 tb.1 eqn) rfl
  · exact False.elim (distinct_types sp tp srange.2 trange.2 cap same)
  · exact False.elim (distinct_types tp sp trange.2 srange.2 cap same.symm)
  · have eqn : ((5*s:ℕ):ZMod q)=((5*t:ℕ):ZMod q) := by
      simpa [root,Nat.cast_mul] using congrArg Neg.neg same
    have hst := small_cast sb.2 tb.2 eqn
    exact Prod.ext (by omega) rfl

/-- At a prime above 5S² there are exactly two different excluded residues
for each divisor condition 5s | q+1, 1 ≤ s ≤ S. -/
theorem card_residues (q S : ℕ) [Fact q.Prime] (cap : 5*S^2<q) :
    (residues q S).card = 2*(indices q S).card := by
  classical
  unfold residues
  rw [Finset.card_image_of_injOn]
  · simp [Nat.mul_comm]
  · intro x hx y hy eqn
    rcases x with ⟨s,a⟩
    rcases y with ⟨t,b⟩
    exact root_pair_injective cap (Finset.mem_product.mp hx).1 (Finset.mem_product.mp hy).1 eqn

/-- Every residue counted above violates the original universal predicate. -/
theorem avoids_residues {n q S : ℕ} [Fact q.Prime] (cap : 5*S^2<q) (h : free n) :
    (n:ZMod q) ∉ residues q S := by
  classical
  intro hin
  obtain ⟨⟨s,b⟩,mem,same⟩ := Finset.mem_image.mp hin
  have hm := (Finset.mem_product.mp mem).1
  have hs := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
  obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hm).2
  have vp : 0<v := by
    by_contra! iz
    have zz : v=0 := by omega
    simp [zz] at hv
  have sp : 0<s := hs.1
  have nn := nonzero_cast sp (bounds sp hs.2 cap).1
  obtain ⟨front,back⟩ := paired_exclusions h (Fact.out : q.Prime).pos sp vp hv
  cases b
  · apply front
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [←same]
    simp [root,nn]
  · apply back
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    rw [←same]
    simp [root]

end SierpinskiNestedSieve

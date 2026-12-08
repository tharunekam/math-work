import OffsetDivisors
import Mathlib.Data.Nat.Factors

/-! Residue-set growth starting with every divisor of a prescribed scale.
A power of a new factor need only connect two opposite scaled residue classes. -/
namespace Sierpinski.ScaledGrowth
open OffsetDivisors

def PowerOpposite (m B q : ℕ) [NeZero m] : Prop :=
  ∃ a b i j : ℕ, a∣B ∧ b∣B ∧
    (a : ZMod m)*(q : ZMod m)^i + (b : ZMod m)*(q : ZMod m)^j = 0

theorem scaled_step {m B n q : ℕ} [NeZero m] (hB : B∣n)
    (hq : PowerOpposite m B q) (hno : ¬Opposite m (q*n)) :
    (residues m n).card < (residues m (q*n)).card := by
  classical
  have div : n∣q*n := ⟨q,Nat.mul_comm _ _⟩
  apply Finset.card_lt_card
  apply lt_of_le_of_ne (residues_mono (m:=m) div)
  intro stable
  have orbit (a : ℕ) (ha : a∣B) : ∀ t : ℕ, (a : ZMod m)*(q : ZMod m)^t∈residues m n := by
    intro t
    induction t with
    | zero => simpa using (mem_residues.mpr ⟨a,ha.trans hB,rfl⟩ : (a : ZMod m)∈residues m n)
    | succ t ih =>
      rw [pow_succ,←mul_assoc,stable]
      exact mul_mem q ih
  obtain ⟨a,b,i,j,ha,hb,eq⟩ := hq
  obtain ⟨u,hu,eu⟩ := mem_residues.mp (orbit a ha i)
  obtain ⟨v,hv,ev⟩ := mem_residues.mp (orbit b hb j)
  apply hno
  exact ⟨u,v,hu.trans div,hv.trans div,(ZMod.natCast_eq_zero_iff _ _).mp
    (by rw [Nat.cast_add,eu,ev,eq])⟩

theorem scaled_length {m B : ℕ} [NeZero m] (L : List ℕ)
    (hq : ∀ q∈L, PowerOpposite m B q) (hno : ¬Opposite m (B*L.prod)) :
    (residues m B).card+L.length ≤ (residues m (B*L.prod)).card := by
  induction L with
  | nil => simp
  | cons q T ih =>
    have assoc : B*(q*T.prod)=q*(B*T.prod) := by ring
    simp only [List.prod_cons,assoc] at hno ⊢
    have div : B*T.prod∣q*(B*T.prod) := ⟨q,Nat.mul_comm _ _⟩
    have before := ih (fun a ha => hq a (List.mem_cons_of_mem _ ha))
      (fun yes => hno (opposite_mono div yes))
    have grow := scaled_step (m:=m) (n:=B*T.prod) (q:=q) (show B∣B*T.prod from ⟨_,rfl⟩)
      (hq q (List.mem_cons_self ..)) hno
    simp only [List.length_cons]
    omega

theorem scaled_opposite_of_factors {m B n : ℕ} [NeZero m] (L : List ℕ)
    (hq : ∀ q∈L, PowerOpposite m B q) (hdiv : L.prod∣n)
    (large : m<2*((residues m B).card+L.length)) : Opposite m (B*n) := by
  by_contra hn
  have div := Nat.mul_dvd_mul_left B hdiv
  have earlier : ¬Opposite m (B*L.prod) := fun yes => hn (opposite_mono div yes)
  have grow := scaled_length L hq earlier
  have cap := half_bound earlier
  omega

private structure Power59 where
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

private def power59 (r : Fin 59) : Power59 :=
  match r.val with
  | 0 => ⟨1,1,1,1⟩
  | 1 => ⟨1,1,0,0⟩
  | 2 => ⟨4,3,19,0⟩
  | 3 => ⟨6,1,10,0⟩
  | 4 => ⟨2,3,10,0⟩
  | 5 => ⟨1,2,5,0⟩
  | 6 => ⟨3,1,3,0⟩
  | 7 => ⟨6,1,2,0⟩
  | 8 => ⟨1,3,7,0⟩
  | 9 => ⟨6,1,5,0⟩
  | 10 => ⟨1,3,3,0⟩
  | 11 => ⟨12,1,13,0⟩
  | 12 => ⟨2,1,5,0⟩
  | 13 => ⟨4,3,3,0⟩
  | 14 => ⟨4,3,1,0⟩
  | 15 => ⟨3,2,10,0⟩
  | 16 => ⟨2,3,5,0⟩
  | 17 => ⟨1,6,2,0⟩
  | 18 => ⟨2,1,2,0⟩
  | 19 => ⟨3,2,1,0⟩
  | 20 => ⟨1,6,10,0⟩
  | 21 => ⟨2,3,2,0⟩
  | 22 => ⟨2,3,3,0⟩
  | 23 => ⟨1,2,2,0⟩
  | 24 => ⟨3,2,4,0⟩
  | 25 => ⟨6,1,3,0⟩
  | 26 => ⟨1,6,3,0⟩
  | 27 => ⟨2,3,4,0⟩
  | 28 => ⟨2,3,1,0⟩
  | 29 => ⟨2,1,1,0⟩
  | 30 => ⟨3,4,19,0⟩
  | 31 => ⟨1,4,3,0⟩
  | 32 => ⟨2,3,4,0⟩
  | 33 => ⟨4,1,5,0⟩
  | 34 => ⟨1,4,5,0⟩
  | 35 => ⟨3,2,4,0⟩
  | 36 => ⟨1,2,2,0⟩
  | 37 => ⟨3,1,7,0⟩
  | 38 => ⟨3,4,1,0⟩
  | 39 => ⟨3,1,1,0⟩
  | 40 => ⟨4,1,3,0⟩
  | 41 => ⟨2,1,2,0⟩
  | 42 => ⟨1,6,2,0⟩
  | 43 => ⟨1,12,13,0⟩
  | 44 => ⟨4,1,1,0⟩
  | 45 => ⟨3,2,2,0⟩
  | 46 => ⟨1,6,5,0⟩
  | 47 => ⟨1,12,1,0⟩
  | 48 => ⟨3,2,5,0⟩
  | 49 => ⟨6,1,1,0⟩
  | 50 => ⟨3,4,3,0⟩
  | 51 => ⟨3,2,3,0⟩
  | 52 => ⟨6,1,2,0⟩
  | 53 => ⟨1,6,1,0⟩
  | 54 => ⟨12,1,1,0⟩
  | 55 => ⟨1,4,1,0⟩
  | 56 => ⟨1,3,1,0⟩
  | 57 => ⟨1,2,1,0⟩
  | _ => ⟨1,1,1,0⟩

set_option maxRecDepth 6000 in
private theorem power59_verified : ∀ r : Fin 59, r.val≠1 →
    let w := power59 r
    w.a∣12 ∧ w.b∣12 ∧
      (w.a : ZMod 59)*(r.val : ZMod 59)^w.i + (w.b : ZMod 59)*(r.val : ZMod 59)^w.j=0 := by
  decide +kernel

theorem every_nonidentity_59 (q : ℕ) (h : q%59≠1) : PowerOpposite 59 12 q := by
  let r : Fin 59 := ⟨q%59,Nat.mod_lt _ (by decide)⟩
  let w := power59 r
  have checked := power59_verified r h
  have cast : (r.val : ZMod 59)=(q : ZMod 59) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_modEq q 59)
  exact ⟨w.a,w.b,w.i,w.j,checked.1,checked.2.1,by rw [←cast]; exact checked.2.2⟩

private theorem seed_six : 6≤(residues 59 12).card := by
  let D : Finset (ZMod 59) := {1,2,3,4,6,12}
  have lower : D ⊆ residues 59 12 := by
    intro z hz
    have known (d : ℕ) (hd : d∣12) : (d : ZMod 59)∈residues 59 12 := mem_residues.mpr ⟨d,hd,rfl⟩
    simp [D] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact known 1 (by decide)
    · exact known 2 (by decide)
    · exact known 3 (by decide)
    · exact known 4 (by decide)
    · exact known 6 (by decide)
    · exact known 12 (by decide)
  have size : D.card=6 := by decide +kernel
  simpa only [size] using Finset.card_le_card lower

/-- All 59 residues are handled by the short power table, so 24 prime factors
outside the identity class give the registered unweighted witness. -/
theorem twentyfour_at_fiftynine {p : ℕ} (hbase : p%278460=1) (hp : 30≤p)
    (h24 : 24≤((((p+59)/60).primeFactorsList).filter (fun q => q%59 != 1)).length) :
    ∃ x : ℕ, p<5*x ∧ 5*x≤3*p ∧ ∃ a b : ℕ, a∣x ∧ b∣x ∧
      ((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  let n := (p+59)/60
  let L := n.primeFactorsList.filter (fun q => q%59 != 1)
  have h60 : p%60=1 := by
    rw [←Nat.mod_mod_of_dvd p (by decide : 60∣278460),hbase]
  have eq : 60*n=p+59 := by dsimp [n]; omega
  have hn : n≠0 := by omega
  have div : L.prod∣n := by
    rw [←Nat.prod_primeFactorsList hn]
    exact List.Sublist.prod_dvd_prod List.filter_sublist
  have enabled : ∀ q∈L, PowerOpposite 59 12 q := by
    intro q hq
    exact every_nonidentity_59 q (by simpa using (List.mem_filter.mp hq).2)
  have len : 24≤L.length := h24
  have needed : 59<2*((residues 59 12).card+L.length) := by
    have start := seed_six
    omega
  obtain ⟨a,b,ha,hb,modulus⟩ := scaled_opposite_of_factors L enabled div needed
  have off : 5*(12*n)-p=59 := by omega
  exact ⟨12*n,by omega,by omega,a,b,ha,hb,Or.inl (off.symm ▸ modulus)⟩

end Sierpinski.ScaledGrowth

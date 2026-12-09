module
prelude
public import Repeated41FactorizationCover
public import Repeated41RootShape
import Init.Omega

@[expose] public section
namespace Repeated41FactorizationCover
open Repeated41RowSplit (ordinary)

private theorem perm_prod {P Q : List Nat} (h : P.Perm Q) : P.prod = Q.prod := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.mul_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem divides_prod {q : Nat} (L : List Nat) (mem : q ∈ L) : q ∣ L.prod := by
  induction L with
  | nil => cases mem
  | cons p L ih =>
    rcases List.mem_cons.mp mem with rfl|ht
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_mul_left_of_dvd (ih ht) p

private theorem no_exceptions (F : Factorization) {m : Nat} (nz : m ≠ 0)
    (no2 : ¬ 2 ∣ m) (no41 : ¬ 41 ∣ m) : ordinaryFactors F m=F.factors m := by
  apply List.filter_eq_self.mpr
  intro q hq
  have dv : q ∣ m := F.prod nz ▸ divides_prod (F.factors m) hq
  exact decide_eq_true ⟨fun eq => no2 (eq ▸ dv),fun eq => no41 (eq ▸ dv)⟩

theorem binary_product (F : Factorization) (a : Nat) (ha : 0<a) (no25 : ¬ 25 ∣ 2^a+1) :
    (ordinaryFactors F (2^a+1)).prod=2^a+1 := by
  obtain ⟨n2,n41⟩ := Repeated41RootArithmetic.binary_excludes a ha no25
  have nz : 2^a+1≠0 := Nat.succ_ne_zero _
  rw [no_exceptions F nz n2 n41,F.prod nz]

theorem repeated_product (F : Factorization) (e : Nat) :
    2*(ordinaryFactors F (1+41^e)).prod=41^e+1 := by
  obtain ⟨u,doubled,pos,n2,n41⟩ := Repeated41RootArithmetic.repeated_shape e
  have nz : u ≠ 0 := by omega
  have pm : (F.factors (1+41^e)).Perm (2::F.factors u) := by
    apply List.Perm.symm
    apply F.unique
    · rw [List.prod_cons,F.prod nz,doubled]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hh
      · exact F.two
      · exact F.primeFactor hh
  have hp := perm_prod (pm.filter (p:=ordinary))
  have drop : (2::F.factors u).filter ordinary=(F.factors u).filter ordinary := by rfl
  rw [drop] at hp
  change (ordinaryFactors F (1+41^e)).prod=(ordinaryFactors F u).prod at hp
  rw [no_exceptions F nz n2 n41,F.prod nz] at hp
  rw [hp,←doubled,Nat.add_comm 1]

theorem no25_of_balance (F : Factorization) (five : F.prime 5) {a e : Nat}
    (P : List Nat) (nd : P.Nodup) (prime : ∀ p ∈ P, F.prime p)
    (exc : ∀ p ∈ P, p≠2 ∧ p≠41)
    (bal : (2^a+1)*(1+41^e)*Repeated41ForestSplit.num P=2^(a+1)*41^e*P.prod) :
    ¬ 25 ∣ 2^a+1 := by
  have whole := (cover F P prime exc bal).nodup_iff.mp nd
  have root := (List.nodup_append.mp (List.nodup_append.mp whole).1).1
  rintro ⟨k,hk⟩
  have nz : k≠0 := by intro eq; rw [eq,Nat.mul_zero] at hk; exact Nat.succ_ne_zero _ hk
  have pm : (F.factors (2^a+1)).Perm (5::5::F.factors k) := by
    apply List.Perm.symm
    apply F.unique
    · rw [List.prod_cons,List.prod_cons,F.prod nz,←Nat.mul_assoc,hk]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hh
      · exact five
      · rcases List.mem_cons.mp hh with rfl|ht
        · exact five
        · exact F.primeFactor ht
  have nd' := ((pm.filter (p:=ordinary)).nodup_iff.mp root)
  change (5::5::ordinaryFactors F k).Nodup at nd'
  exact (List.nodup_cons.mp nd').1 (List.mem_cons_self ..)

theorem row (F : Factorization) (p : Nat) : p+1=
    2^((F.factors (p+1)).count 2)*41^((F.factors (p+1)).count 41)*(ordinaryFactors F (p+1)).prod :=
  (F.prod (n:=p+1) (Nat.succ_ne_zero p)).symm.trans (Repeated41RowSplit.split_list _)

end Repeated41FactorizationCover
#print axioms Repeated41FactorizationCover.binary_product
#print axioms Repeated41FactorizationCover.repeated_product
#print axioms Repeated41FactorizationCover.no25_of_balance
#print axioms Repeated41FactorizationCover.row

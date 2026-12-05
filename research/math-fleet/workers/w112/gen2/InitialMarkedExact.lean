import RelativeChains

/-! Integral exactness of the initially marked cone chart, with arbitrary
missing lower faces, in the canonical chain convention of MO364725. -/
namespace W112.InitialMarkedExact
open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m p : ℕ}

def cone (v : Fin m) (c : Face m → ℤ) (s : Face m) : ℤ :=
  if v∈s then sgn s v*c (s.erase v) else 0

private theorem cone_old (v : Fin m) (c : Face m → ℤ) (r : Face m) (vr : v∉r) :
    bd (cone v c) r=c r := by
  rw [bd_apex_supported v (cone v c) (fun s hs => by simp [cone,hs]) vr]
  simp only [cone,Finset.mem_insert_self,ite_true,Finset.erase_insert vr,←mul_assoc,sgn_square,one_mul]

/-- The integral cone on a closed physical chain has that chain as boundary. -/
theorem cone_boundary_of_cycle (v : Fin m) (c : Face m → ℤ) (closed : ∀s,bd c s=0) :
    bd (cone v c)=c := by
  classical
  funext s
  by_cases vs : v∈s
  · let error : Face m → ℤ := fun t => bd (cone v c) t+(-1)*c t
    have supported (t : Face m) (off : v∉t) : error t=0 := by simp [error,cone_old v c t off]
    have zero (t : Face m) : bd error t=0 := by
      change bd (fun x => bd (cone v c) x+(-1)*c x) t=0
      rw [bd_add_mul,bd_bd,closed]
      ring
    have main := bd_apex_supported v error supported (Finset.notMem_erase v s)
    rw [zero,Finset.insert_erase vs] at main
    have cancel := congrArg (sgn s v * ·) main
    have nil : error s=0 := by simpa [←mul_assoc,sgn_square] using cancel.symm
    change bd (cone v c) s+(-1)*c s=0 at nil
    omega
  · exact cone_old v c s vs

/-- Exact integral kernel/image identity on initial marked coordinates: a marked
chain is relatively closed iff a combination of old PRESENT faces gives its
signed coefficients on every missing marked coordinate. -/
theorem marked_exact_iff {X : Family m} (v : Fin m) (hX : IsComplex X) (ac : Acyclic X)
    (b : Face m → ℤ) (grade : Grade (p+2) b) (apex : ∀ s,v∉s → b s=0) :
    IsChain X p (bd b) ↔ ∃ u : Face m → ℤ,IsChain X (p+1) u ∧
      (∀ T,v∈T → u T=0) ∧ ∀ r,v∉r → insert v r∉X →
        bd u r=sgn (insert v r) v*b (insert v r) := by
  classical
  constructor
  · intro relative
    obtain ⟨w,hw,fill⟩ := ac p (bd b) relative (bd_bd b)
    let u : Face m → ℤ := fun T => if v∈T then 0 else w T
    refine ⟨u,?_,fun T hv => by simp [u,hv],?_⟩
    · intro T nonzero
      have nw : w T≠0 := fun h => nonzero (by simp [u,h])
      exact hw T nw
    · intro r vr miss
      have old : bd u r=bd w r := by
        unfold bd
        apply Finset.sum_congr rfl
        intro j _
        by_cases jv : j=v
        · subst j
          have zero : w (insert v r)=0 := by
            by_contra ne
            exact miss (hw _ ne).1
          simp [u,zero]
        · have off : v∉insert j r := fun h => (Finset.mem_insert.mp h).elim (Ne.symm jv) vr
          simp [u,off]
      exact old.trans ((fill r).trans (bd_apex_supported v b apex vr))
  · rintro ⟨u,hu,_old,agree⟩
    let c := cone v (bd u)
    have face (s : Face m) (out : s∉X) : c s=b s := by
      by_cases vs : v∈s
      · have eq := agree (s.erase v) (Finset.notMem_erase _ _)
          (by rwa [Finset.insert_erase vs])
        rw [Finset.insert_erase vs] at eq
        change cone v (bd u) s=b s
        simp only [cone,if_pos vs,eq,←mul_assoc,sgn_square,one_mul]
      · simp [c,cone,vs,apex s vs]
    have boundary := boundary_is_chain hX hu
    have dc (s : Face m) (nz : c s≠0) : s.card=p+2 := by
      have vs : v∈s := by by_contra off; exact nz (by simp [c,cone,off])
      have hit : bd u (s.erase v)≠0 := fun h => nz (by simp [c,cone,vs,h])
      have small := (boundary _ hit).2
      rw [Finset.card_erase_of_mem vs] at small
      omega
    let z : Face m → ℤ := fun s => c s+(-1)*u s
    have dz (s : Face m) (nz : z s≠0) : s.card=p+2 := by
      by_cases cc : c s=0
      · have uu : u s≠0 := fun h => nz (by simp [z,cc,h])
        exact (hu s uu).2
      · exact dc s cc
    apply (cycle_lift_iff hX ac b grade).2
    refine ⟨z,dz,?_,?_⟩
    · intro s
      change bd (fun t => c t+(-1)*u t) s=0
      have identity : bd c=bd u := cone_boundary_of_cycle v (bd u) (bd_bd u)
      rw [bd_add_mul,identity]
      ring
    · intro s out
      have zero : u s=0 := by
        by_contra ne
        exact out (hu s ne).1
      simp [z,zero,face s out]

#print axioms W112.InitialMarkedExact.marked_exact_iff

end W112.InitialMarkedExact

import CoverChains

/-! A shared old top simplex accounts for the unique ambiguity on two marked
ridge coordinates. A single new physical coface provides the remaining unit. -/
namespace W112.SharedCoface

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains W112.CoverChains

variable {m p : ℕ}

def atom (j : Face m) (t : Face m) : ℤ := if j=t then 1 else 0

def signedApex (a : Fin m) (r t : Face m) : ℤ :=
  if t=insert a r then sgn (insert a r) a else 0

private theorem only_term {X : Family m} {j r : Face m} {v : Fin m} {f : Face m → ℤ}
    (off : v ∉ r) (joint : insert v r=j)
    (only : ∀ b : Fin m, b ∉ r → insert b r ∈ X → insert b r=j)
    (supported : ∀ t, f t ≠ 0 → t ∈ X) :
    bd f r=sgn j v*f j := by
  classical
  unfold bd
  rw [Finset.sum_eq_single v]
  · rw [joint]
  · intro b hb ne
    have out := (Finset.mem_sdiff.mp hb).2
    have zero : f (insert b r)=0 := by
      by_contra nz
      have eq := (only b out (supported _ nz)).trans joint.symm
      have mem : b ∈ insert v r := eq ▸ Finset.mem_insert_self b r
      exact ne ((Finset.mem_insert.mp mem).resolve_right out)
    rw [zero,mul_zero]
  · intro no
    exact (no (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,off⟩)).elim

/-- Two integral cycles with the same coordinates outside the old complex
differ on the two marked ridges by a multiple of the actual old column. -/
theorem shared_old_ambiguity {X : Family m} (ac : Acyclic X) {j r s : Face m}
    {v w : Fin m} (vr : v ∉ r) (ws : w ∉ s)
    (jr : insert v r=j) (js : insert w s=j)
    (onlyR : ∀ b : Fin m, b ∉ r → insert b r ∈ X → insert b r=j)
    (onlyS : ∀ b : Fin m, b ∉ s → insert b s ∈ X → insert b s=j)
    {z h : Face m → ℤ} (gz : Grade (p+2) z) (gh : Grade (p+2) h)
    (cz : ∀ t, bd z t=0) (ch : ∀ t, bd h t=0) (same : ∀ t, t ∉ X → z t=h t) :
    ∃ c : ℤ, z r-h r=sgn j v*c ∧ z s-h s=sgn j w*c := by
  let d (t : Face m) := z t+(-1)*h t
  have hd : IsChain X (p+1) d := by
    intro t nz
    constructor
    · by_contra out
      exact nz (by simp [d,same t out])
    · by_cases e : z t=0
      · exact gh t (fun hh => nz (by simp [d,e,hh]))
      · exact gz t e
  have closed (t : Face m) : bd d t=0 := by
    change bd (fun q => z q+(-1)*h q) t=0
    rw [bd_add_mul,cz,ch]
    ring
  obtain ⟨f,hf,fill⟩ := ac (p+1) d hd closed
  have supp (t : Face m) (nz : f t≠0) := (hf t nz).1
  refine ⟨f j,?_,?_⟩
  · have eq := (fill r).symm.trans (only_term vr jr onlyR supp)
    simpa only [d,neg_one_mul,← sub_eq_add_neg] using eq
  · have eq := (fill s).symm.trans (only_term ws js onlyS supp)
    simpa only [d,neg_one_mul,← sub_eq_add_neg] using eq

/-- The signed relative coordinate indexed by the two present ridges descends
to projected cycle classes, even when their common top face is old. -/
theorem relative_coordinate_unique {X : Family m} (ac : Acyclic X) {j r s : Face m}
    {v w : Fin m} (vr : v ∉ r) (ws : w ∉ s)
    (jr : insert v r=j) (js : insert w s=j)
    (onlyR : ∀ b : Fin m, b ∉ r → insert b r ∈ X → insert b r=j)
    (onlyS : ∀ b : Fin m, b ∉ s → insert b s ∈ X → insert b s=j)
    {z h : Face m → ℤ} (gz : Grade (p+2) z) (gh : Grade (p+2) h)
    (cz : ∀ t, bd z t=0) (ch : ∀ t, bd h t=0) (same : ∀ t, t ∉ X → z t=h t) :
    sgn j w*z r-sgn j v*z s=sgn j w*h r-sgn j v*h s := by
  obtain ⟨c,er,es⟩ := shared_old_ambiguity ac vr ws jr js onlyR onlyS gz gh cz ch same
  linear_combination (sgn j w)*er-(sgn j v)*es

/-- The shared simplex and the signed apex coface of just the first ridge give a
unimodular two-column section on arbitrary values on these two ridges. -/
theorem actual_shared_section {j r s : Face m} {v w a : Fin m}
    (vr : v ∉ r) (ws : w ∉ s) (jr : insert v r=j) (js : insert w s=j)
    (ar : a ∉ r) (as_ : a ∉ s) (diff : s≠r) (z : Face m → ℤ) :
    ∃! c : ℤ × ℤ,
      c.1*bd (atom j) r+c.2*bd (signedApex a r) r=z r ∧
      c.1*bd (atom j) s+c.2*bd (signedApex a r) s=z s := by
  have orow : bd (atom j) r=sgn j v := by
    rw [←jr]
    exact bd_unit_insert r vr
  have ocol : bd (atom j) s=sgn j w := by
    rw [←js]
    exact bd_unit_insert s ws
  have newR : bd (signedApex a r) r=1 := by
    change bd (fun t : Face m => if t=insert a r then sgn (insert a r) a else 0) r=1
    exact (apex_unit_section a ar ar).trans (if_pos rfl)
  have newS : bd (signedApex a r) s=0 := by
    change bd (fun t : Face m => if t=insert a r then sgn (insert a r) a else 0) s=0
    exact (apex_unit_section a ar as_).trans (if_neg diff)
  simp only [orow,ocol,newR,newS,mul_one,mul_zero,add_zero]
  let k := sgn j w*z s
  have eval : k*sgn j w=z s := by
    calc
      _ = (sgn j w*sgn j w)*z s := by dsimp [k]; ring
      _ = z s := by rw [sgn_square,one_mul]
  refine ⟨(k,z r-k*sgn j v),⟨by dsimp only; ring,eval⟩,?_⟩
  rintro ⟨b,d⟩ ⟨er,es⟩
  change b*sgn j v+d=z r at er
  change b*sgn j w=z s at es
  have eq : b=k := by
    change b=sgn j w*z s
    rw [←es]
    calc
      b = b*(sgn j w*sgn j w) := by rw [sgn_square,mul_one]
      _ = _ := by ring
  apply Prod.ext eq
  change d=z r-k*sgn j v
  rw [←eq,←er]
  ring

end W112.SharedCoface

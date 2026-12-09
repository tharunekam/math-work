prelude
import Support26407ChainAnchors
import Support26407PackingRemainder
import Support26407FactorSupport

/-! Finite continuation coverage and cost along the complete actual supplier path. -/
namespace Support26407SievePath
open Support26407ChainStep Support26407ChainGeometry Support26407ChainAnchors
open Support26407PackingCosts Support26407FactorSupport Force8191Euler

/-- The complete known Euler product and the actual leaf-successor bits. -/
def root (c : Search) (K : List Nat) (q : Nat) : Node :=
  ⟨q,eulerNum (K++[q]),(K++[q]).prod,anchorMask (q+1) c.anchors⟩

private theorem path_order {q : Nat} {tail : List Nat} (large : 1 < q)
    (steps : SupplierSteps q tail) : (q::tail).Pairwise (· < ·) := by
  induction tail generalizing q with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨⟨k,hk,edge⟩,rest⟩ := steps
    have lower := Nat.mul_le_mul_right q hk
    have lt : q < p := by omega
    have ordered := ih (Nat.lt_trans large lt) rest
    obtain ⟨above,_⟩ := List.pairwise_cons.mp ordered
    refine List.pairwise_cons.mpr ⟨?_,ordered⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | member
    · exact lt
    · exact Nat.lt_trans lt (above t member)

private structure Trace (c : Search) (V out reserve : List Nat) (s : Node)
    (tail known : List Nat) (history : List (Nat × Nat)) : Prop where
  inside : s.q::tail ⊆ out
  ordered : V.Perm (known ++ (tail ++ reserve))
  num : s.num = eulerNum known
  den : s.den = known.prod
  start : s.used = used c.anchors history
  old : ∀ h ∈ history, h.1 ∈ known ∧ h.2 ∣ h.1+1

/-- The local table and primality tests imply all-depth search coverage.
Physical Euler balance supplies each strict ratio test; supplier uniqueness
supplies each fresh-anchor test. No edge-eligibility hypothesis is needed. -/
theorem covered_of_local (c : Search) (d : Nat) {V K out : List Nat} (laws : Laws V K out)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v) (positive : ∀ p ∈ V, 0 < p)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (large : ∀ p ∈ out, 1 < p) (anchorsIn : c.anchors ⊆ V)
    (allowed : ∀ p ∈ out, p ∉ c.forbidden) (survives : ∀ p ∈ out, c.composite p = false)
    (smallListed : ∀ q ∈ out, ∀ p ∈ out, ∀ k, 2 ≤ k → k ≤ c.cutoff →
      p = k*q-1 → k ∈ c.multipliers)
    {q : Nat} {tail : List Nat} (inside : q::tail ⊆ out) (steps : SupplierSteps q tail) :
    Covered c d (root c K q) tail := by
  have startBig := large q (inside (List.mem_cons_self ..))
  have chainND : (q::tail).Nodup := (path_order startBig steps).imp Nat.ne_of_lt
  let reserve := Support26407PackingPhysical.remainder out (q::tail)
  have split := Support26407PackingPhysical.split out (q::tail) chainND inside
  let valid (s : Node) (xs : List Nat) := ∃ known history, Trace c V out reserve s xs known history
  apply cover_of_steps c d valid _ _ _ _ steps
  · intro s k xs witnessed hk cut
    obtain ⟨known,hist,tr⟩ := witnessed
    let p := (next c s k).q
    have here : s.q ∈ out := tr.inside (List.mem_cons_self ..)
    have hp : p ∈ out := tr.inside (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hpV := outside_mem laws hp
    have hq := large s.q here
    have mulpos := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < s.q)
    have successor : p+1=k*s.q := by change k*s.q-1+1=k*s.q; omega
    have listed := smallListed s.q here p hp k hk cut rfl
    have sep := (List.pairwise_append.mp (tr.ordered.nodup_iff.mp laws.nodup)).2.2
    have prior : ∀ h ∈ hist, h.1 ∈ V ∧ h.1 ≠ p ∧ h.2 ∣ h.1+1 := by
      intro h hh
      obtain ⟨ink,dv⟩ := tr.old h hh
      exact ⟨tr.ordered.mem_iff.mpr (List.mem_append_left _ ink),
        sep _ ink _ (List.mem_cons_self ..),dv⟩
    have disj := disjoint_of_unique c.anchors V hist hk hq (p:=p) rfl hpV prior
      (fun a ha => laws.unique a (anchorsIn ha))
    rw [← tr.start] at disj
    have order : V.Perm ((known++[p]) ++ (xs++reserve)) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using tr.ordered
    have pass := eligible_of_physical c s k hu hv V known (xs++reserve) positive order balance
      tr.num tr.den (allowed p hp) (survives p hp) disj
    have updates := next_exact c s k known tr.num tr.den
    refine ⟨listed,pass,known++[p],(p,k)::hist,?_,order,updates.1,updates.2,?_,?_⟩
    · exact fun _ h => tr.inside (List.mem_cons_of_mem _ h)
    · change s.used ||| _ = used c.anchors hist ||| _
      rw [tr.start]
    · intro pair h
      rcases List.mem_cons.mp h with rfl | back
      · exact ⟨List.mem_append_right _ (List.mem_cons_self ..),
          successor ▸ Nat.dvd_mul_right k s.q⟩
      · obtain ⟨hm,hd⟩ := tr.old pair back
        exact ⟨List.mem_append_left _ hm,hd⟩
  · refine ⟨K++[q],[(q,q+1)],inside,?_,rfl,rfl,?_,?_⟩
    · have all := laws.parts.trans (List.Perm.append_left K split)
      simpa only [reserve,List.append_assoc,List.cons_append,List.nil_append] using all
    · simp [root,used]
    · intro pair h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨List.mem_append_right _ (List.mem_cons_self ..),Nat.dvd_refl _⟩

/-- An actual path is charged by the recursively computed finite price at
any depth, once actual small multipliers and primality are recognized. -/
theorem price_of_local (c : Search) (d : Nat) {V K out : List Nat} (laws : Laws V K out)
    {u v : Nat} (hu : 0 < u) (hv : 0 < v) (positive : ∀ p ∈ V, 0 < p)
    (balance : (u+1)*(v+1)*eulerNum V = 2*u*v*V.prod)
    (large : ∀ p ∈ out, 1 < p) (anchorsIn : c.anchors ⊆ V)
    (allowed : ∀ p ∈ out, p ∉ c.forbidden) (survives : ∀ p ∈ out, c.composite p = false)
    (smallListed : ∀ q ∈ out, ∀ p ∈ out, ∀ k, 2 ≤ k → k ≤ c.cutoff →
      p = k*q-1 → k ∈ c.multipliers)
    {q : Nat} {tail : List Nat} (inside : q::tail ⊆ out) (steps : SupplierSteps q tail) :
    mass (cost out) (q::tail) ≤ price c d (root c K q) * denominator out :=
  price_sound c d out (large q (inside (List.mem_cons_self ..))) inside
    (covered_of_local c d laws hu hv positive balance large anchorsIn allowed survives smallListed inside steps)

#print axioms covered_of_local
#print axioms price_of_local
end Support26407SievePath

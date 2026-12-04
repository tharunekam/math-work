import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Coordinate faces characterize four-cycles in cube subgraphs

This research helper supplies the converse to the canonical reduction's
`no_square_of_c4_free`. It uses only the already proved flip interface, and
does not use the remaining Erdős 86 reduction hypotheses.
-/

open SimpleGraph

namespace MathFleet.W33.CubeBridge

abbrev flip {n : ℕ} (v : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update v i (!v i)

lemma cube_common_neighbor {n : ℕ} (v w : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) (hw : w ≠ v)
    (hi : (hypercube n).Adj (flip v i) w)
    (hj : (hypercube n).Adj (flip v j) w) :
    w = flip (flip v i) j := by
  obtain ⟨k, hk⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hi
  obtain ⟨l, hl⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp hj
  change w = flip (flip v i) k at hk
  change w = flip (flip v j) l at hl
  have hlj : l ≠ j := by
    intro h
    subst l
    apply hw
    simpa only [flip, OMA.R_Erdos86_erdos_86_R2.flip_invol] using hl
  have hkj : k = j := by
    by_contra hkj
    have hjk : j ≠ k := fun h => hkj h.symm
    have h := congrFun (hk.symm.trans hl) j
    simp [flip, Function.update_of_ne hij.symm,
      Function.update_of_ne hjk, Function.update_of_ne hlj.symm] at h
  simpa only [hkj] using hk

lemma c4_free_of_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n)
    (hface : ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
      ¬ (H.Adj v (flip v i) ∧
        H.Adj (flip v i) (flip (flip v i) j) ∧
        H.Adj (flip (flip v i) j) (flip v j) ∧
        H.Adj (flip v j) v)) :
    ¬ cycleGraph 4 ⊑ H := by
  rintro ⟨f⟩
  have e01 : H.Adj (f 0) (f 1) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (0 : Fin 4) 1)
  have e12 : H.Adj (f 1) (f 2) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (1 : Fin 4) 2)
  have e23 : H.Adj (f 2) (f 3) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (2 : Fin 4) 3)
  have e30 : H.Adj (f 3) (f 0) :=
    f.toHom.map_adj (by decide : (cycleGraph 4).Adj (3 : Fin 4) 0)
  obtain ⟨i, hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e01)
  obtain ⟨j, hj⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp (hH e30.symm)
  change f 1 = flip (f 0) i at hi
  change f 3 = flip (f 0) j at hj
  have hij : i ≠ j := by
    intro h
    have h13 : f (1 : Fin 4) = f 3 := by simpa only [hi, hj, h]
    exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)
  have h20 : f (2 : Fin 4) ≠ f 0 := by
    intro h
    exact (by decide : (2 : Fin 4) ≠ 0) (f.injective h)
  have h2 : f 2 = flip (flip (f 0) i) j :=
    cube_common_neighbor (f 0) (f 2) hij h20
      (by simpa only [hi] using hH e12)
      (by simpa only [hj] using hH e23.symm)
  apply hface (f 0) i j hij
  exact ⟨by simpa only [hi] using e01,
    by simpa only [hi, h2] using e12,
    by simpa only [h2, hj] using e23,
    by simpa only [hj] using e30⟩

lemma c4_free_iff_no_square {n : ℕ} (H : SimpleGraph (Fin n → Bool))
    (hH : H ≤ hypercube n) :
    (¬ cycleGraph 4 ⊑ H) ↔
      ∀ (v : Fin n → Bool) (i j : Fin n), i ≠ j →
        ¬ (H.Adj v (flip v i) ∧
          H.Adj (flip v i) (flip (flip v i) j) ∧
          H.Adj (flip (flip v i) j) (flip v j) ∧
          H.Adj (flip v j) v) := by
  constructor
  · intro hfree v i j hij
    exact OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  · exact c4_free_of_no_square H hH

end MathFleet.W33.CubeBridge

/-!
Replace an entire coordinate face by a different square-free graph and
retain boundary edges only at inside endpoints of an independent class.
The two complementary classes give an exact edge deficit comparison under
global extremality, without assuming any local optimality inside the face.
-/

namespace MathFleet.W33.CutReplacement

open SimpleGraph MathFleet.W33.CubeBridge
open scoped BigOperators Classical

variable {V : Type*} {n : ℕ}
abbrev Vtx (n : ℕ) := Fin n → Bool
abbrev step (x : Vtx n) (i : Fin n) := MathFleet.W33.CubeBridge.flip x i

def gate (a b p q h k : Prop) : Prop :=
  (a ∧ b ∧ k) ∨ (¬ (a ∧ b) ∧ h ∧ (a → p) ∧ (b → q))

def splice (H K : SimpleGraph V) (U P : V → Prop) : SimpleGraph V where
  Adj x y := gate (U x) (U y) (P x) (P y) (H.Adj x y) (K.Adj x y)
  symm.symm x y h := by
    rcases h with ⟨hx,hy,hK⟩ | ⟨hno,hH,hp,hq⟩
    · exact Or.inl ⟨hy,hx,hK.symm⟩
    · exact Or.inr ⟨fun hyx => hno ⟨hyx.2,hyx.1⟩, hH.symm,hq,hp⟩
  loopless.irrefl x h := by
    rcases h with ⟨_,_,hk⟩ | ⟨_,hh,_,_⟩
    · exact K.irrefl hk
    · exact H.irrefl hh

lemma splice_le {H K B : SimpleGraph V} (hH : H ≤ B) (hK : K ≤ B) (U P : V → Prop) :
    splice H K U P ≤ B := by
  intro x y h
  rcases h with ⟨_,_,hk⟩ | ⟨_,hh,_,_⟩
  · exact hK hk
  · exact hH hh

def fixedBits (J : Finset (Fin n)) (w x : Vtx n) : Prop := ∀ k ∈ J, x k = w k

lemma fixedBits_flip_iff (J : Finset (Fin n)) (w v : Vtx n) (i : Fin n) (hi : i ∉ J) :
    fixedBits J w (step v i) ↔ fixedBits J w v := by
  constructor <;> intro h k hk
  · have hki : k ≠ i := fun e => hi (e ▸ hk)
    simpa only [step, MathFleet.W33.CubeBridge.flip, Function.update_of_ne hki] using h k hk
  · have hki : k ≠ i := fun e => hi (e ▸ hk)
    simpa only [step, MathFleet.W33.CubeBridge.flip, Function.update_of_ne hki] using h k hk

lemma free_of_two_inside (J : Finset (Fin n)) (w v : Vtx n) (i : Fin n)
    (h0 : fixedBits J w v) (h1 : fixedBits J w (step v i)) : i ∉ J := by
  intro hi
  have hh : (step v i) i = v i := (h1 i hi).trans (h0 i hi).symm
  have he : (! v i) = v i := (OMA.R_Erdos86_erdos_86_R2.flip_self v i).symm.trans hh
  cases hx : v i <;> simp [hx] at he

def threeClosed (a b c d : Prop) : Prop :=
  (a → b → c → d) ∧ (b → c → d → a) ∧ (c → d → a → b) ∧ (d → a → b → c)

lemma fixedBits_threeClosed (J : Finset (Fin n)) (w v : Vtx n) {i j : Fin n} (hij : i ≠ j) :
    threeClosed (fixedBits J w v) (fixedBits J w (step v i))
      (fixedBits J w (step (step v i) j)) (fixedBits J w (step v j)) := by
  let a := fixedBits J w v
  let b := fixedBits J w (step v i)
  let c := fixedBits J w (step (step v i) j)
  let d := fixedBits J w (step v j)
  have hc : step (step v i) j = step (step v j) i := OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  have freeB (hb : b) (hc' : c) : j ∉ J := free_of_two_inside J w (step v i) j hb hc'
  have freeD (hd : d) (hc' : c) : i ∉ J := by
    apply free_of_two_inside J w (step v j) i hd
    change fixedBits J w (step (step v i) j) at hc'
    rwa [← hc]
  change threeClosed a b c d
  exact ⟨fun ha hb hc' => (fixedBits_flip_iff J w v j (freeB hb hc')).2 ha,
    fun hb hc' hd => (fixedBits_flip_iff J w v i (freeD hd hc')).1 hb,
    fun hc' hd ha => (fixedBits_flip_iff J w v i (freeD hd hc')).2 ha,
    fun hd ha hb => (fixedBits_flip_iff J w (step v i) j (free_of_two_inside J w v j ha hd)).2 hb⟩

set_option maxHeartbeats 1000000 in
lemma gate_square_impossible
    (a b c d pa pb pc pd h0 h1 h2 h3 k0 k1 k2 k3 : Prop)
    (hcl : threeClosed a b c d)
    (hind : ¬ (pa ∧ pb) ∧ ¬ (pb ∧ pc) ∧ ¬ (pc ∧ pd) ∧ ¬ (pd ∧ pa))
    (hh : ¬ (h0 ∧ h1 ∧ h2 ∧ h3)) (hk : ¬ (k0 ∧ k1 ∧ k2 ∧ k3)) :
    ¬ (gate a b pa pb h0 k0 ∧ gate b c pb pc h1 k1 ∧
      gate c d pc pd h2 k2 ∧ gate d a pd pa h3 k3) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    simp_all [gate, threeClosed, ha, hb, hc, hd] <;> tauto

theorem c4_free_splice_fixedBits (H K : SimpleGraph (Vtx n))
    (hH : H ≤ hypercube n) (hK : K ≤ hypercube n)
    (hfH : ¬ cycleGraph 4 ⊑ H) (hfK : ¬ cycleGraph 4 ⊑ K)
    (J : Finset (Fin n)) (w : Vtx n) (P : Vtx n → Prop)
    (hind : ∀ x y : Vtx n, (hypercube n).Adj x y → ¬ (P x ∧ P y)) :
    ¬ cycleGraph 4 ⊑ splice H K (fixedBits J w) P := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (splice_le hH hK _ _)
  intro v i j hij
  let a := v
  let b := step v i
  let c := step (step v i) j
  let d := step v j
  have hedge (x : Vtx n) (k : Fin n) : (hypercube n).Adj x (step x k) :=
    OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mpr ⟨k,rfl⟩
  have hdc : (hypercube n).Adj d c := by
    have he : c = step d i := OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
    rw [he]
    exact hedge d i
  exact gate_square_impossible _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fixedBits_threeClosed J w v hij)
    ⟨hind a b (hedge a i), hind b c (hedge b j), hind c d hdc.symm, hind d a (hedge a j).symm⟩
    (OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfH v hij)
    (OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free K hfK v hij)

def bitWeight (v : Vtx n) : ℕ := ∑ k : Fin n, if v k then 1 else 0

lemma bitWeight_parity_step (v : Vtx n) (i : Fin n) :
    bitWeight (step v i) % 2 ≠ bitWeight v % 2 := by
  let I := (Finset.univ : Finset (Fin n)).erase i
  have he : (∑ k ∈ I, if (step v i) k then (1 : ℕ) else 0) =
      ∑ k ∈ I, if v k then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [step, MathFleet.W33.CubeBridge.flip, Function.update_of_ne hki]
  have h1 := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => if (step v i) k then (1 : ℕ) else 0) (Finset.mem_univ i)
  have h0 := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun k => if v k then (1 : ℕ) else 0) (Finset.mem_univ i)
  change (∑ k ∈ I, if (step v i) k then (1 : ℕ) else 0) +
    (if (step v i) i then 1 else 0) = bitWeight (step v i) at h1
  change (∑ k ∈ I, if v k then (1 : ℕ) else 0) + (if v i then 1 else 0) = bitWeight v at h0
  rw [he, OMA.R_Erdos86_erdos_86_R2.flip_self v i] at h1
  cases hb : v i <;> simp [hb] at h0 h1 <;> omega

lemma parity_classes_independent (x y : Vtx n) (h : (hypercube n).Adj x y) :
    (¬ (bitWeight x % 2 = 0 ∧ bitWeight y % 2 = 0)) ∧
    (¬ (bitWeight x % 2 ≠ 0 ∧ bitWeight y % 2 ≠ 0)) := by
  obtain ⟨i,hi⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp h
  change y = step x i at hi
  subst y
  have hn := bitWeight_parity_step x i
  omega

noncomputable def edgeInd (G : SimpleGraph V) (x y : V) : ℕ := if G.Adj x y then 1 else 0
noncomputable def insideInd (G : SimpleGraph V) (U : V → Prop) (x y : V) : ℕ :=
  if U x ∧ U y then edgeInd G x y else 0
noncomputable def cutInd (G : SimpleGraph V) (U : V → Prop) (x y : V) : ℕ :=
  if (U x ∧ ¬ U y) ∨ (¬ U x ∧ U y) then edgeInd G x y else 0

def arcMass (f : Vtx n → Vtx n → ℕ) : ℕ := ∑ i : Fin n, ∑ v : Vtx n, f v (step v i)

lemma arcMass_edges (G : SimpleGraph (Vtx n)) (hG : G ≤ hypercube n) :
    arcMass (edgeInd G) = 2 * G.edgeSet.ncard :=
  OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree G hG

set_option maxHeartbeats 1000000 in
lemma two_gates_account (H K : SimpleGraph V) (U P : V → Prop) (x y : V) :
    edgeInd (splice H K U P) x y + edgeInd (splice H K U (fun v => ¬ P v)) x y +
        2 * insideInd H U x y + cutInd H U x y =
      2 * edgeInd H x y + 2 * insideInd K U x y := by
  by_cases hx : U x <;> by_cases hy : U y <;> by_cases px : P x <;> by_cases py : P y <;>
    by_cases hh : H.Adj x y <;> by_cases hk : K.Adj x y <;>
    simp [splice, gate, edgeInd, insideInd, cutInd, hx, hy, px, py, hh, hk]

lemma two_gates_arc_account (H K : SimpleGraph (Vtx n)) (U P : Vtx n → Prop) :
    arcMass (edgeInd (splice H K U P)) + arcMass (edgeInd (splice H K U (fun v => ¬ P v))) +
        2 * arcMass (insideInd H U) + arcMass (cutInd H U) =
      2 * arcMass (edgeInd H) + 2 * arcMass (insideInd K U) := by
  have heq : (∑ i : Fin n, ∑ v : Vtx n,
      (edgeInd (splice H K U P) v (step v i) +
        edgeInd (splice H K U (fun v => ¬ P v)) v (step v i) +
        2 * insideInd H U v (step v i) + cutInd H U v (step v i))) =
      ∑ i : Fin n, ∑ v : Vtx n,
        (2 * edgeInd H v (step v i) + 2 * insideInd K U v (step v i)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro v _
    exact two_gates_account H K U P v (step v i)
  simpa only [arcMass, Finset.sum_add_distrib, ← Finset.mul_sum] using heq

/-- Actual global edge optimality bounds the deficit incurred on every
fixed-coordinate subcube against every square-free trial graph K.
Each undirected internal or cut edge is counted twice by arcMass. -/
theorem global_fixedBits_replacement_bound (H K : SimpleGraph (Vtx n))
    (hH : H ≤ hypercube n) (hK : K ≤ hypercube n)
    (hfH : ¬ cycleGraph 4 ⊑ H) (hfK : ¬ cycleGraph 4 ⊑ K)
    (hmax : ∀ G : SimpleGraph (Vtx n), G ≤ hypercube n → (¬ cycleGraph 4 ⊑ G) →
      G.edgeSet.ncard ≤ H.edgeSet.ncard)
    (J : Finset (Fin n)) (w : Vtx n) :
    2 * arcMass (insideInd K (fixedBits J w)) ≤
      2 * arcMass (insideInd H (fixedBits J w)) + arcMass (cutInd H (fixedBits J w)) := by
  let U := fixedBits J w
  let P : Vtx n → Prop := fun v => bitWeight v % 2 = 0
  have bound (C : Vtx n → Prop)
      (hind : ∀ x y : Vtx n, (hypercube n).Adj x y → ¬ (C x ∧ C y)) :
      arcMass (edgeInd (splice H K U C)) ≤ arcMass (edgeInd H) := by
    have hsub := splice_le hH hK U C
    have hfree := c4_free_splice_fixedBits H K hH hK hfH hfK J w C hind
    have hc := hmax (splice H K U C) hsub hfree
    rw [arcMass_edges _ hsub, arcMass_edges H hH]
    omega
  have h0 := bound P (fun x y h => (parity_classes_independent x y h).1)
  have h1 := bound (fun v => ¬ P v) (fun x y h => (parity_classes_independent x y h).2)
  have ha := two_gates_arc_account H K U P
  change 2 * arcMass (insideInd K U) ≤ 2 * arcMass (insideInd H U) + arcMass (cutInd H U)
  omega

end MathFleet.W33.CutReplacement
#print "FLEET_AUDIT_f91f879e33d32d90e678b0bac8472207"
#print axioms _root_.MathFleet.W33.CubeBridge.cube_common_neighbor
#print "FLEET_AUDIT_26c9de495e48dd2f6c12a6c52f3b85b1"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_of_no_square
#print "FLEET_AUDIT_75279d28a6a12ff130da23d390e0cbb1"
#print axioms _root_.MathFleet.W33.CubeBridge.c4_free_iff_no_square
#print "FLEET_AUDIT_5ceb7fca2e9004cd6e2bd2063532cdf6"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_self
#print "FLEET_AUDIT_52200eb3edba9cfa929c228a1d6c9d75"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_comm
#print "FLEET_AUDIT_5cc48737b88d2f1c23e5a20eaae3c234"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip
#print "FLEET_AUDIT_0d7ceb157d00d6457c6e8cd8bc871836"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free
#print "FLEET_AUDIT_8a3a52cc61b7523a1e074009adb4e8d9"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree
#print "FLEET_AUDIT_c9b322cc1c811977feb2154eff20b545"
#print axioms _root_.MathFleet.W33.CutReplacement.splice_le
#print "FLEET_AUDIT_bb6546d829d76bf324c6834c1a120aae"
#print axioms _root_.MathFleet.W33.CutReplacement.fixedBits_flip_iff
#print "FLEET_AUDIT_011ffd5ad44b6089588395cde0f4bf2c"
#print axioms _root_.MathFleet.W33.CutReplacement.free_of_two_inside
#print "FLEET_AUDIT_b4e00b59b02f4b602f56ad825d7f1247"
#print axioms _root_.MathFleet.W33.CutReplacement.fixedBits_threeClosed
#print "FLEET_AUDIT_446d5e740d6e1a9d6be9f75a0192a39b"
#print axioms _root_.MathFleet.W33.CutReplacement.gate_square_impossible
#print "FLEET_AUDIT_8ed84e96f2edc37ff70f3f036c4a6d6f"
#print axioms _root_.MathFleet.W33.CutReplacement.c4_free_splice_fixedBits
#print "FLEET_AUDIT_3307a578966c167d6ee33f87f28c7236"
#print axioms _root_.MathFleet.W33.CutReplacement.bitWeight_parity_step
#print "FLEET_AUDIT_3c4109a268d3ea7eeba3cb3e6156a3f3"
#print axioms _root_.MathFleet.W33.CutReplacement.parity_classes_independent
#print "FLEET_AUDIT_c6c1d9d994cea24bca2eb5e5a5297453"
#print axioms _root_.MathFleet.W33.CutReplacement.arcMass_edges
#print "FLEET_AUDIT_38584ad00692f0332f0655ef98fe3985"
#print axioms _root_.MathFleet.W33.CutReplacement.two_gates_account
#print "FLEET_AUDIT_34c3ce7273a39739697988d28656e253"
#print axioms _root_.MathFleet.W33.CutReplacement.two_gates_arc_account
#print "FLEET_AUDIT_3a83d08b2e0daa46e0dc20b408af7d84"
#print axioms _root_.MathFleet.W33.CutReplacement.global_fixedBits_replacement_bound

/- SPDX-License-Identifier: Apache-2.0
Every finite checked family can be avoided on one common increasing
subsequence. The winning play may depend on the finite family.
-/
import W19OutcomeFusion
import W19FiniteAvoidance
namespace W19UniformAvoidance
open W19PlainFinish W19ControlShape W19RecordedChoice W19GamePrediction W19GlobalTurns
  W19LateBranchRules W19FamilyReduction W19CertifiedCover W19FiniteAvoidance W19OutcomeFusion

theorem batches (sets : ℕ→List Entry) (checked : ∀ n,(sets n).all Checks=true)
    (P : Pay V V) (bad : ¬P none) (noTriangle : ¬Triangle P) (f : ℕ→ℕ) (hf : StrictMono f)
    (floor : ℕ) (win : RootWin f P floor) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ n,RootWin (f∘h) (Outside (sets n) P) floor := by
  let p := markCounts (root 2) []
  let t := increasing (p.interleave p) floor
  let games (n : ℕ) := t.score (Outside (sets n) P)
  apply fuse f games
  intro n s hs
  have hw : RootWin (f∘s) P floor := PairGame.outcomeSubsequence (t.score P) f s hs true win
  exact avoid (sets n) (checked n) P bad noTriangle (f∘s) (hf.comp hs) floor hw

abbrev Key := List ℕ × List ℕ

def key (e : Entry) : Key := (e.leftRecord,e.rightRecord)

private def hasKey (k : Key) : Result → Prop
  | none => False
  | some ((l,_),(r,_),_) => l=k.1 ∧ r=k.2

private theorem outside_keys (es : List Entry) (P : Pay V V) :
    Outside es P = fun z => P z ∧ ∀ k∈es.map key,¬hasKey k z := by
  funext z
  apply propext
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro k hk
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
    exact h.2 e he
  · intro h
    exact ⟨h.1,fun e he => h.2 (key e) (List.mem_map.mpr ⟨e,he,rfl⟩)⟩

/-- The same extracted subsequence works for every finite certificate list,
including lists presented only after the subsequence has been selected. -/
theorem allFinite (P : Pay V V) (bad : ¬P none) (noTriangle : ¬Triangle P) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) :
    ∃ h : ℕ→ℕ,StrictMono h ∧ ∀ es : List Entry,es.all Checks=true →
      RootWin (f∘h) (Outside es P) floor := by
  classical
  let witnessed (ks : List Key) := ∃ es : List Entry,es.all Checks=true ∧ es.map key=ks
  let sample (ks : List Key) : List Entry := if ok : witnessed ks then ok.choose else []
  have clean (ks : List Key) : (sample ks).all Checks=true := by
    by_cases ok : witnessed ks
    · simpa only [sample,dif_pos ok] using ok.choose_spec.1
    · simp [sample,ok]
  have exactKeys (ks : List Key) (ok : witnessed ks) : (sample ks).map key=ks := by
    simpa only [sample,dif_pos ok] using ok.choose_spec.2
  let decode (i : ℕ) := (Encodable.decode (α:=List Key) i).getD []
  obtain ⟨h,hh,w⟩ := batches (fun i => sample (decode i)) (fun i => clean (decode i))
    P bad noTriangle f hf floor win
  refine ⟨h,hh,?_⟩
  intro es he
  let ks := es.map key
  have eq : decode (Encodable.encode ks)=ks := by simp [decode]
  have hw := w (Encodable.encode ks)
  rw [eq,outside_keys,exactKeys ks ⟨es,he,rfl⟩] at hw
  rw [outside_keys]
  exact hw

end W19UniformAvoidance

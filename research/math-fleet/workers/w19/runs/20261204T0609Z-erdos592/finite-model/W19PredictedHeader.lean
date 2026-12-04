/-
A local two-residual header handshake. The LabelledGame interface comes
from the accepted Erdős 591 proof (via W19GamePrediction). The definitions
Allocate, HeaderReader, headerCount and headerIndices and the proof of
mergeAllocations below are from that source, credit @aliuyar1234,
Apache 2.0, commit 618a8ba165fb9d0097808c5bf546444d1790f289.
The clockedHeader constructor, extraction, and predictBeforeSharedHeader
are new w19 work. No three-level script or Ramsey simulation is assumed.
-/
import W19GamePrediction

namespace W19PredictedHeader
open Filter W19GamePrediction

private def Allocate (f : ℕ → ℕ) : ℕ → (List ℕ → ℕ → Prop) → Prop
  | 0, K => ∀ᶠ i in atTop, K [] (f i)
  | n+1, K => ∀ᶠ i in atTop, Allocate f n (fun ms => K (f i :: ms))

inductive HeaderReader where
  | first | second | both

def HeaderReader.reads : HeaderReader → Bool → Bool
  | .first, b => !b
  | .second, b => b
  | .both, _ => true

def headerCount (b : Bool) (plan : List HeaderReader) : ℕ :=
  (plan.filter (fun r => r.reads b)).length

def headerIndices (b : Bool) (xs : List (HeaderReader × ℕ)) : List ℕ :=
  (xs.filter (fun p => p.1.reads b)).map Prod.snd

private theorem mergeAllocations (f : ℕ → ℕ) (hf : StrictMono f) (plan : List HeaderReader)
    (P Q : List ℕ → ℕ → Prop) (hp : Allocate f (headerCount false plan) P)
    (hq : Allocate f (headerCount true plan) Q) (floor : ℕ) :
    ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ), xs.map Prod.fst = plan ∧
      (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
      P (headerIndices false xs) total ∧ Q (headerIndices true xs) total := by
  have fresh (a : ℕ) : ∀ᶠ i in atTop, a < f i :=
    (eventually_gt_atTop a).mono fun i h => h.trans_le (hf.id_le i)
  induction plan generalizing P Q floor with
  | nil =>
    obtain ⟨i,hi,hi',hfresh⟩ := (hp.and (hq.and (fresh floor))).exists
    exact ⟨[],f i,rfl,by simpa using hfresh,hi,hi'⟩
  | cons r rs ih =>
    have consStep (v : ℕ) (hv : floor < v) (xs : List (HeaderReader × ℕ)) (t : ℕ)
        (h : (v :: (xs.map Prod.snd ++ [t])).Pairwise (· < ·)) :
        (floor :: (((r,v)::xs).map Prod.snd ++ [t])).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro x hx
      change x ∈ v :: (xs.map Prod.snd ++ [t]) at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hv
      · exact hv.trans ((List.pairwise_cons.mp h).1 x hx)
    cases r with
    | first =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      obtain ⟨i,hi,hl⟩ := (hp.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hq (f i)
      exact ⟨(.first,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | second =>
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hl⟩ := (hq.and (fresh floor)).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hp hi (f i)
      exact ⟨(.second,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩
    | both =>
      change ∀ᶠ i in atTop, Allocate f (headerCount false rs) (fun m => P (f i :: m)) at hp
      change ∀ᶠ i in atTop, Allocate f (headerCount true rs) (fun m => Q (f i :: m)) at hq
      obtain ⟨i,hi,hi',hl⟩ := (hp.and (hq.and (fresh floor))).exists
      obtain ⟨xs,t,hxs,hs,hp',hq'⟩ := ih _ _ hi hi' (f i)
      exact ⟨(.both,f i)::xs,t,congrArg _ hxs,consStep _ hl _ _ hs,hp',hq'⟩

/-- Exactly the increasing Builder actions at one entered node: n indices
then its physical arity. Non-increasing actions go directly to bad. The
continuation is already a labelled residual and may contain any further game. -/
def clockedHeader {A : Type} (bad : A) (next : List ℕ → ℕ → LabelledGame A) :
    ℕ → List ℕ → ℕ → LabelledGame A
  | 0, seen, last => .builder fun v =>
      if last < v then next seen.reverse v else .terminal bad
  | n+1, seen, last => .builder fun v =>
      if last < v then clockedHeader bad next n (v :: seen) v else .terminal bad

private theorem allocateClocked {A : Type} (bad : A) (next : List ℕ → ℕ → LabelledGame A)
    (P : A → Prop) (hb : ¬ P bad) (f : ℕ → ℕ) (n : ℕ) (seen : List ℕ) (last : ℕ)
    (h : ((clockedHeader bad next n seen last).score P).outcome f true) :
    Allocate f n (fun ms total => ((next (seen.reverse ++ ms) total).score P).outcome f true) := by
  induction n generalizing seen last with
  | zero =>
    change ∀ᶠ i in atTop, ((if last < f i then next seen.reverse (f i)
      else LabelledGame.terminal bad).score P).outcome f true at h
    apply h.mono
    intro i hi
    split at hi
    · simpa using hi
    · exact (hb hi).elim
  | succ n ih =>
    change ∀ᶠ i in atTop, ((if last < f i then clockedHeader bad next n (f i :: seen) (f i)
      else LabelledGame.terminal bad).score P).outcome f true at h
    apply h.mono
    intro i hi
    split at hi
    · simpa [List.reverse_cons,List.append_assoc] using ih (f i :: seen) (f i) hi
    · exact (hb hi).elim

private theorem scoreRecordForget {A : Type} (t : LabelledGame A) (P : A → Prop)
    (past : List ℕ) : ((t.recordHistory past).score (fun z => P z.2)) = t.score P := by
  induction t generalizing past with
  | terminal => rfl
  | architect t ih => exact congrArg PairGame.architect (funext fun n => ih n _)
  | builder t ih => exact congrArg PairGame.builder (funext fun n => ih n _)

private theorem predictLabel {A C : Type} [Finite C] (t : LabelledGame A)
    (P : A → Prop) (color : A → C) (f : ℕ → ℕ) (h : (t.score P).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c, (t.score (fun z => P z ∧ color z = c)).outcome (f ∘ g) true := by
  obtain ⟨g,hg,c,hc⟩ := t.predictFiniteHistory P (fun _ z => color z) f h
  exact ⟨g,hg,c,by rwa [scoreRecordForget t (fun z => P z ∧ color z = c) []] at hc⟩

/-- With the two local quotas in scope, predict independent finite labels
(in particular, words of the now-bounded lengths). On a single subsequence,
every afterwards selected exact-quota merge plan can then be opened using
common numeric indices and arity, preserving the strengthened residuals.
Neither equality of the predicted labels nor a playable subsequent schedule
is asserted. Other already-winning games survive the same thinning. -/
theorem predictBeforeSharedHeader {A B C D J : Type} [Finite C] [Finite D]
    (f : ℕ → ℕ) (hf : StrictMono f) (badA : A) (badB : B)
    (ka : List ℕ → ℕ → LabelledGame A) (kb : List ℕ → ℕ → LabelledGame B)
    (P : A → Prop) (Q : B → Prop) (badP : ¬ P badA) (badQ : ¬ Q badB)
    (cA : A → C) (cB : B → D) (n m a b : ℕ)
    (hA : ((clockedHeader badA ka n [] a).score P).outcome f true)
    (hB : ((clockedHeader badB kb m [] b).score Q).outcome f true)
    (other : J → PairGame) (ho : ∀ j, (other j).outcome f true) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ u v,
      (∀ j, (other j).outcome (f ∘ g) true) ∧
      ∀ plan : List HeaderReader, headerCount false plan = n → headerCount true plan = m →
        ∀ floor : ℕ, ∃ (xs : List (HeaderReader × ℕ)) (total : ℕ),
          xs.map Prod.fst = plan ∧ (floor :: (xs.map Prod.snd ++ [total])).Pairwise (· < ·) ∧
          ((ka (headerIndices false xs) total).score (fun z => P z ∧ cA z = u)).outcome (f ∘ g) true ∧
          ((kb (headerIndices true xs) total).score (fun z => Q z ∧ cB z = v)).outcome (f ∘ g) true := by
  obtain ⟨g,hg,u,hu⟩ := predictLabel _ P cA f hA
  obtain ⟨k,hk,v,hv⟩ := predictLabel _ Q cB (f ∘ g) ((PairGame.outcomeSubsequence _ f g hg true) hB)
  let s := g ∘ k
  have hs : StrictMono s := hg.comp hk
  have hU := PairGame.outcomeSubsequence _ (f ∘ g) k hk true hu
  refine ⟨s,hs,u,v,(fun j => (other j).outcomeSubsequence f s hs true (ho j)),?_⟩
  intro plan hn hm floor
  have hap := allocateClocked badA ka (fun z => P z ∧ cA z = u) (fun h => badP h.1)
    (f ∘ s) n [] a hU
  have hbp := allocateClocked badB kb (fun z => Q z ∧ cB z = v) (fun h => badQ h.1)
    (f ∘ s) m [] b hv
  simp only [List.reverse_nil,List.nil_append] at hap hbp
  exact mergeAllocations (f ∘ s) (hf.comp hs) plan _ _ (hn ▸ hap) (hm ▸ hbp) floor

end W19PredictedHeader

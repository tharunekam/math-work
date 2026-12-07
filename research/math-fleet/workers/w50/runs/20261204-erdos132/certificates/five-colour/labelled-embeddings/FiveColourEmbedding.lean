import FiveColourEmbeddingCore
import PatternRestriction

namespace Erdos132.FiveColourEmbedding
open Erdos132.PatternRestriction Erdos132.ReflectedPattern

theorem hue_comm {n k : Nat} [NeZero k] (w : Nat) (i j : Fin n) :
    hue (k:=k) w i j = hue w j i := by
  simp only [hue,digit,min_comm i.val j.val,max_comm i.val j.val]

theorem label_hue {n k : Nat} [NeZero k] (w : Nat) (i j : Fin n) :
    label (hue (k:=k) w) i j = hue w i j := by
  rcases le_total i j with h | h
  · simp [label,min_eq_left h,max_eq_right h]
  · simpa only [label,min_eq_right h,max_eq_left h] using hue_comm (k:=k) w j i

def embedding {m a n b : Nat} [NeZero a] [NeZero n] [NeZero b]
    {small large : Nat} {w : Witness} (h : pins m a n b small large w = true) :
    Embedding (hue (n:=m) (k:=a) small) (hue (n:=n) (k:=b) large) := by
  obtain ⟨pair,edges⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sites,hues⟩ := Bool.and_eq_true_iff.mp pair
  have hs := of_decide_eq_true sites
  have hc := of_decide_eq_true hues
  have he := of_decide_eq_true edges
  refine ⟨⟨permutation w.sites,fun {i j} eq => hs i j eq⟩,
    ⟨permutation w.hues,fun {i j} eq => hc i j eq⟩,?_⟩
  intro i j hij
  simp only [label_hue]
  exact he i j hij

theorem transport {m a n b : Nat} [NeZero a] [NeZero n] [NeZero b] {small large : Nat}
    {w : Witness} (h : pins m a n b small large w = true)
    (realized : Realizable (hue (n:=n) (k:=b) large)) :
    Realizable (hue (n:=m) (k:=a) small) :=
  restrict_realization (embedding h) realized

theorem excludes {m a n b : Nat} [NeZero a] [NeZero n] [NeZero b] {small large : Nat}
    {w : Witness} (h : pins m a n b small large w = true)
    (bad : ¬ Realizable (hue (n:=m) (k:=a) small)) :
    ¬ Realizable (hue (n:=n) (k:=b) large) :=
  fun realized => bad (transport h realized)

end Erdos132.FiveColourEmbedding
#print axioms Erdos132.FiveColourEmbedding.transport
#print axioms Erdos132.FiveColourEmbedding.excludes

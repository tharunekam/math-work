import ReflectedGramCore

namespace Erdos132.FiveColourEmbedding
open Erdos132.ReflectedPattern

def hue {n k : Nat} [NeZero k] (word : Nat) (i j : Fin n) : Fin k :=
  Fin.ofNat k (digit n word i.val j.val)

def permutation {n m : Nat} [NeZero m] (code : Nat) (i : Fin n) : Fin m :=
  Fin.ofNat m ((code >>> (4*i.val)) % 16)

structure Witness where
  sites : Nat
  hues : Nat
  deriving DecidableEq

def pins (m a n b : Nat) [NeZero a] [NeZero n] [NeZero b]
    (small large : Nat) (w : Witness) : Bool :=
  decide (∀ i j : Fin m, permutation (m:=n) w.sites i = permutation w.sites j → i = j) &&
  decide (∀ i j : Fin a, permutation (m:=b) w.hues i = permutation w.hues j → i = j) &&
  decide (∀ i j : Fin m, i ≠ j →
    hue (k:=b) large (permutation (m:=n) w.sites i) (permutation w.sites j) =
      permutation w.hues (hue (k:=a) small i j))

end Erdos132.FiveColourEmbedding

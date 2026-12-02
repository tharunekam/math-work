module
public import A350417PackedEngine
@[expose] public section
namespace A350417.Event.Numeric.Avail

def each (stock : Nat) (pred : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, target, _, mask, inc => if target=0 then pred mask inc else false
  | steps+1, target, cap, mask, inc =>
    if target=0 then pred mask inc else
      strict (min target cap) fun s =>
      if s=0 ∨ s*(s+1)<2*target then true else
      each stock pred steps target (s-1) mask inc &&
        (if stock.testBit s then
          strict (target-s) fun r =>
          strict (mask + 2^s) fun m =>
          strict (inc + s*64^s) fun c =>
          each stock pred steps r (s-1) m c
        else true)

def check (n H : Nat) : Nat → Nat → Nat → Nat → Nat → Catalog → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1,t,free,avail,old,accepted =>
    each avail (fun m inc =>
      strict (old+inc) fun next =>
      strict (firstDigit (n+1) next) fun d =>
      strict (t+d) fun u =>
      let suffixes := tails (t,m) accepted
      if H ≤ u then suffixes.contains [] else
        strict (next / (64^d)) fun shifted =>
        strict (shifted%64) fun released =>
        strict (avail ^^^ m) fun remaining =>
        strict (shifted-released) fun future =>
        check n H fuel u released remaining future suffixes)
      (n+1) free (n-1) 0 0

end A350417.Event.Numeric.Avail

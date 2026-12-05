"""Generate and independently replay the short-run, 52-tick strip certificate."""
from pathlib import Path

WORDS = ('0001100000010110000011000000101111000001100000011000',
         '0001100000011000000101100000110000001011110000011000')
ANCHOR = 11538963464875811362
WIDTH = 6
LENGTH = 52


def scalar(old, wall, outside):
    cells = (wall, *(old >> j & 1 for j in range(WIDTH)), outside)
    return sum((cells[j] ^ (cells[j+1] | cells[j+2])) << j for j in range(WIDTH))


def image(s, bit):
    return {scalar(x,bit,z) for x in s for z in (0,1)}


def encode(s):
    return sum(1<<x for x in s)


def word_bits(w):
    return sum(int(c)<<i for i,c in enumerate(w))


def generate():
    anchor={x for x in range(64) if (ANCHOR>>x)&1}
    masks=[]; observed=[]
    for stable,entry in enumerate([set(range(64)),anchor]):
        by_word=[]
        for w in WORDS:
            assert len(w)==LENGTH
            s=entry
            path=[encode(s)]; output=[]
            for c in w:
                bits={int(c) | (x&1) for x in s}
                if stable:
                    assert len(bits)==1
                    output.append(next(iter(bits)))
                s=image(s,int(c))
                path.append(encode(s))
            assert s<=anchor
            if stable:
                observed.append(sum(b<<i for i,b in enumerate(output)))
            by_word.append(path)
        masks.append(by_word)
    for a in WORDS:
        for b in WORDS:
            assert '0'*7 not in a+b and '1'*5 not in a+b
    tags=('false','true')
    rows='\n'.join(f'  | {tags[s]}, {tags[m]} => ['+', '.join(hex(k) for k in masks[s][m])+']'
                   for s in (0,1) for m in (0,1))
    header='''import Rule30EqualBlocks

/-! Two 52-tick words that capture all 64 six-cell eastern windows.
Any concatenation has at most six successive white ticks and four
successive black ticks. The letter at tick zero is the low bit. -/

namespace W51.MixedClock.ShortWords
'''
    words='\n'.join(f'  | {tags[m]} => {hex(word_bits(w))}' for m,w in enumerate(WORDS))
    vis='\n'.join(f'  | {tags[m]} => {hex(v)}' for m,v in enumerate(observed))
    source=header+'\nprivate def word : Bool → Nat\n'+words+'''
def symbol (m : Bool) (j : ℕ) : Bool := (word m).testBit j

private def masks : Bool → Bool → List Nat
'''+rows+'''

private def phase (l m : Bool) (j : ℕ) (x : Window) : Bool :=
  ((masks l m).getD j 0).testBit x.index

private def visible : Bool → Nat
'''+vis+'''

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem initial : ∀ m x, phase false m 0 x = true := by decide

private theorem ticks : ∀ (l m : Bool) (j : Fin 52) (x : Window) (z : Bool),
    phase l m j.val x = true → phase l m (j.val+1) (step (symbol m j.val) z x) = true := by
  intro l m
  cases l <;> cases m <;> decide

private theorem restart : ∀ l m m' x,
    phase l m 52 x = true → phase true m' 0 x = true := by decide

private theorem observations : ∀ (m : Bool) (j : Fin 52) (x : Window),
    phase true m j.val x = true → (symbol m j.val || x.one) = (visible m).testBit j.val := by
  intro m
  cases m <;> decide

def certificate : EqualBlocks.Certificate where
  length := 52
  positive := by decide
  symbol := symbol
  phase := phase
  initial := initial
  tick l m j hj x z := ticks l m ⟨j,hj⟩ x z
  restart := restart
  stable_masked m j hj x y hx hy :=
    (observations m ⟨j,hj⟩ x hx).trans (observations m ⟨j,hj⟩ y hy).symm

/-- The singleton cannot follow any periodic concatenation of the two short-run words. -/
theorem excludes (N p : ℕ) (sel : ℕ → Bool) (hp : 0 < p)
    (period : ∀ b, sel (b+p) = sel b) : ¬ EqualBlocks.follows certificate N sel :=
  EqualBlocks.excludes certificate N p sel hp period

def joined (a b : Bool) (t : ℕ) : Bool :=
  if t < 52 then symbol a t else symbol b (t-52)

/-- These bounds include runs crossing any of the four possible block boundaries. -/
theorem bounded_runs : ∀ (a b : Bool) (i : Fin 52),
    (∃ e : Fin 7, joined a b (i.val + e.val) = true) ∧
    (∃ e : Fin 5, joined a b (i.val + e.val) = false) := by decide

theorem distinct_words : symbol false 12 ≠ symbol true 12 := by decide

end W51.MixedClock.ShortWords
'''
    first=next(i for i,(a,b) in enumerate(zip(*WORDS)) if a!=b)
    source=source.replace('symbol false 12 ≠ symbol true 12',f'symbol false {first} ≠ symbol true {first}')
    return source


if __name__=='__main__':
    print(generate(),end='')

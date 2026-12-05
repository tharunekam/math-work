from pathlib import Path
out=Path(__file__).resolve().parent
tab=(out/'potential18.bin').read_bytes()
assert len(tab)==2**18 and max(tab)==230
chunks=[hex(int.from_bytes(tab[i:i+256],'little')) for i in range(0,len(tab),256)]
def tree(seq,loBit):
 if len(seq)==1:return seq[0]
 h=len(seq)//2
 return f'(if s.testBit {loBit+len(seq).bit_length()-2} then {tree(seq[h:],loBit)} else {tree(seq[:h],loBit)})'
src=['import Init\n\nnamespace Four18']
for i in range(64):
 src.append(f'def page{i} (s : Nat) : Nat :=\n  '+tree(chunks[i*16:(i+1)*16],8))
src.append('def packed (s : Nat) : Nat :=\n  '+tree([f'page{i} s' for i in range(64)],12))
src.append('''def potential (s : Nat) : Nat := min 230 (((packed s) >>> (8*(s%256))) % 256)

def bitNat (b : Bool) : Nat := if b then 1 else 0
def next (s : Nat) (l r : Bool) : Nat :=
  let d := 2*s + bitNat l + 524288*bitNat r
  (d ^^^ ((d >>> 1) ||| (d >>> 2))) % 262144

def mass (s : Nat) : Nat :=
  (if s.testBit 0 then 0 else 1) + (if s.testBit 1 then 0 else 1) +
  (if s.testBit 2 then 0 else 1) + (if s.testBit 3 then 0 else 1)

def holds (s : Nat) (r : Bool) : Bool :=
  decide (min (potential (next s false r)) (potential (next s true r)) + 33*mass s ≤ potential s+52)

def block (fromIdx : Nat) : Nat → Bool
  | 0 => true
  | n+1 => holds (fromIdx+n) false && holds (fromIdx+n) true && block fromIdx n

theorem block_sound {b n : Nat} (h : block b n = true) {k : Nat} (hk : k < n) (r : Bool) :
    holds (b+k) r = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [block, Bool.and_eq_true] at h
    by_cases he : k = n
    · subst k
      cases r
      · exact h.1.1
      · exact h.1.2
    · exact ih h.2 (by omega)

end Four18

#print axioms Four18.block_sound''')
(out/'Four18Table.lean').write_text('\n\n'.join(src)+'\n')
(out/'Probe.lean').write_text('''import Four18Table
open Four18
set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem batch0 : block 0 128 = true := by decide
#print axioms batch0
''')

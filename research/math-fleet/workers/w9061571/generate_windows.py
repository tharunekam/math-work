"""Prepare a small interval certificate, preserving the exact registered theorem."""
from pathlib import Path
import hashlib,re
D=Path(__file__).resolve().parent
s=(D/'original/million-source.lean').read_text()
assert hashlib.sha256(s.encode()).hexdigest() == '245d3d292afbb5b88ba9eb79b2ac4863ddccbd845c1d326d70d087c976435c8e'
# Pack the original exact bitmap into bounded numerals. B_eq still checks it in Lean.
bitmap = re.search(r'def B : ℕ := (0x[0-9a-f]+)', s)
value = int(bitmap[1], 16)
chunks = []
while value:
 chunks.append(value & ((1 << 8192) - 1))
 value >>= 8192
packed = ('noncomputable def B : ℕ :=\n'
 '  List.rec 0 (fun a _ rest => a ||| (rest <<< 8192))\n    (' +
 ' ::\n     '.join(hex(chunk) for chunk in chunks) + ' :: [])')
s = s[:bitmap.start()] + packed + s[bitmap.end():]
start=s.index('/-- After step');stop=s.index('/-- The exceptions:',start)
window=(D/'optimization/WindowSound.lean').read_text()
window=window[window.index('def clippedShift'):window.index('end A262982Window')]
s=s[:start]+re.sub(r'\bNat\b(?!\.)', 'ℕ', window)+'\n'+s[stop:]
start=s.index('private theorem shift_sound');stop=s.index('private theorem mask_bit',start)
s=s[:start]+'''private theorem window_rep (off width m k : ℕ)
    (h : (clippedShift B off width ((m+1)*(m+2)/2)).testBit k = true) :
    Rep (off+k) (m+1) := by
  obtain ⟨hle, hb⟩ := clippedShift_sound h
  obtain ⟨x,y,hy,hxy⟩ := B_sound _ hb
  refine ⟨by omega,x,y,hy,?_⟩
  rw [show m+1+1=m+2 by omega]
  omega

noncomputable def windowMask (i mask : ℕ) : ℕ :=
  (mask >>> (i*65536)) &&& (2^65536-1)
noncomputable def windowState (i : ℕ) : ℕ × ℕ :=
  pairFold (fun m => clippedShift B (i*65536) 65536 ((m+1)*(m+2)/2)) 1413

private theorem window_inv (i : ℕ) :
    (∀ k, (windowState i).1.testBit k = true →
      ∃ z, Rep (i*65536+k) z) ∧
    (∀ k, (windowState i).2.testBit k = true →
      ∃ z₁ z₂, z₁ ≠ z₂ ∧ Rep (i*65536+k) z₁ ∧ Rep (i*65536+k) z₂) := by
  obtain ⟨h1,h2⟩ := pairFold_sound
    (fun m => clippedShift B (i*65536) 65536 ((m+1)*(m+2)/2)) 1413
  constructor
  · intro k h
    obtain ⟨m,_,hm⟩ := h1 k h
    exact ⟨m+1,window_rep _ _ _ _ hm⟩
  · intro k h
    obtain ⟨a,b,hab,ha,hb⟩ := h2 k h
    exact ⟨a+1,b+1,by omega,window_rep _ _ _ _ ha,window_rep _ _ _ _ hb⟩

'''+s[stop:]
start=s.index('/-- The single kernel computation.');stop=s.index('private theorem bit_of_mask',start)
checks=[]
for i in range(16):
 checks.append(f'''private theorem window_left_{i} :
    (windowState {i}).1 &&& windowMask {i} MASK1 = windowMask {i} MASK1 := by decide +kernel
private theorem window_right_{i} :
    (windowState {i}).2 &&& windowMask {i} MASK2 = windowMask {i} MASK2 := by decide +kernel
private theorem window_check_{i} :
    (windowState {i}).1 &&& windowMask {i} MASK1 = windowMask {i} MASK1 ∧
    (windowState {i}).2 &&& windowMask {i} MASK2 = windowMask {i} MASK2 :=
  ⟨window_left_{i}, window_right_{i}⟩
''')
checks.append('''private theorem window_checked (i : ℕ) (hi : i < 16) :
    (windowState i).1 &&& windowMask i MASK1 = windowMask i MASK1 ∧
    (windowState i).2 &&& windowMask i MASK2 = windowMask i MASK2 := by
  interval_cases i
'''+''.join(f'  · exact window_check_{i}\n'for i in range(16)))
s=s[:start]+'\n'.join(checks)+'\n'+s[stop:]
old='''  have hlt : n < 1000001 := by omega
  have hpos : 0 < a n := by
    have hb := bit_of_mask check1 (mask_bit (l := [0, 1]) (by simp; omega) hlt)
    obtain ⟨z, -, hr⟩ := (st_inv 1413).1 n hb
    exact a_pos hr'''
new='''  have hlt : n < 1000001 := by omega
  let i := n/65536
  let k := n%65536
  have hk : k < 65536 := Nat.mod_lt _ (by decide)
  have he : n = i*65536+k := by dsimp [i,k]; omega
  have hi : i < 16 := by dsimp [i]; omega
  obtain ⟨check1,check2⟩ := window_checked i hi
  have hpos : 0 < a n := by
    have hm : MASK1.testBit n = true := mask_bit (l := [0,1]) (by simp;omega) hlt
    rw [he] at hm
    have hb := bit_of_mask check1 (projected_mask hm hk)
    obtain ⟨z,hr⟩ := (window_inv i).1 k hb
    rw [← he] at hr
    exact a_pos hr'''
assert old in s;s=s.replace(old,new)
old='''  have hb := bit_of_mask check2 (mask_bit hEX hlt)
  obtain ⟨z1, z2, hne, hr1, hr2⟩ := (st_inv 1413).2 n hb
  exact a_ne_one hne hr1 hr2 ha'''
new='''  have hm : MASK2.testBit n = true := mask_bit hEX hlt
  rw [he] at hm
  have hb := bit_of_mask check2 (projected_mask hm hk)
  obtain ⟨z1,z2,hne,hr1,hr2⟩ := (window_inv i).2 k hb
  rw [← he] at hr1 hr2
  exact a_ne_one hne hr1 hr2 ha'''
assert old in s;s=s.replace(old,new)
out=D/'window-variant';(out/'proofs').mkdir(parents=True,exist_ok=True)
p=out/'proofs/oeis-a262982.R2.H1.lean';p.write_text(s)
pre='prelude\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.Nat.Gcd\nimport Init.Data.List.Basic\nimport Init.TacticsExtra\nimport Init.Omega\n'
nums=pre+s[s.index('noncomputable def orSh'):s.index('private theorem orSh_cons')]
nums+=s[s.index('def ys0'):s.index('private theorem YS_pos')]
nums=re.sub(r'private theorem shifts\d+_eq[^\n]*\n','',nums)
nums+=s[s.index('noncomputable def Bx'):s.index('private theorem B_eq')]
nums+=s[s.index('def clippedShift'):s.index('theorem clippedShift_sound')]
nums+=s[s.index('def pairFold'):s.index('theorem pairFold_succ')]
nums+=s[s.index('def EX'):s.index('/-! ### Soundness')]
nums+=s[s.index('noncomputable def windowMask'):s.index('private theorem window_inv')]
directory=D/'stock-local/packed-windows';directory.mkdir(parents=True,exist_ok=True)
basis=nums[:nums.index('def clippedShift')]+s[s.index('private theorem B_eq'):s.index('def clippedShift')]
(directory/'basis.lean').write_text(basis.replace('ℕ','Nat'))
for i in range(16):
 t=nums+checks[i];(directory/f'part{i}.lean').write_text(t.replace('ℕ','Nat'))
print('Compact source',p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())

"""Adapt the attributed finite soundness proof to the exact one-million registered claim."""
from pathlib import Path
import hashlib,json,re
D=Path(__file__).resolve().parent
j=json.loads((D/'coverage.json').read_bytes());rows=j['selected_rows'];bound=1000000
s=(D/'original/prior-189775.lean').read_text()
s=s.replace('import OMAReductions.R_oeis_a262982_R1','import OMAReductions.R_oeis_a262982_R2')
i=s.index('namespace A262982Fin')
s=s[:s.index('/-!')]+'''/-!
Proves the registered A262982 R2.H1 through one million.
Adapted from YevhenDiachenko0's R1.H1 proof in upstream PR 189775, original
Git blob 1198072f67898d97e4c418a87d6a3ef1a6581373, under Apache License 2.0.
The generic counting and bitset soundness lemmas below retain that author's argument.
The million-case finite certificate, independently enumerated sparse witness rows,
and split kernel evaluations are supplied by worker W9061571.
-/\n\n'''+s[i:]
s=s.replace('A262982Fin','A262982Million').replace('OMA.R_oeis_a262982_R1.H1','OMA.R_oeis_a262982_R2.H1')
s=s.replace('100001','1000001').replace('100000','1000000') # corrected next
s=s.replace('10000001','1000001')
s=s.replace('446','1413').replace('List.range 18','List.range 32').replace('x ≤ 17','x ≤ 31')
a=s.index('/-- All `y`');b=s.index('/-- After step',a)
ys=', '.join(str(y)for y,v in rows);shifts=', '.join(str(v)for y,v in rows)
bx=sum(1<<x**4 for x in range(32));mask=(1<<(bound+1))-1;bv=0
for y,v in rows:bv|=bx<<v
bv &= mask
pieces=[]
for chunk,start in enumerate(range(0,len(rows),16)):
 part=rows[start:start+16];lhs='['+', '.join(str(y)for y,v in part)+']';rhs='['+', '.join(str(v)for y,v in part)+']'
 pieces.append(f'def ys{chunk} : List ℕ := {lhs}\ndef shifts{chunk} : List ℕ := {rhs}\nprivate theorem shifts{chunk}_eq : ys{chunk}.map (fun y => y * cop y y) = shifts{chunk} := by decide +kernel\n')
count=(len(rows)+15)//16
ysdef=' ++ '.join('ys'+str(k)for k in range(count))
ssdef=' ++ '.join('shifts'+str(k)for k in range(count))
bits='0x'+format(bv,'x')
data='\n'.join(pieces)+f'''\ndef YS : List ℕ := {ysdef}
def SHIFTS : List ℕ := {ssdef}
private theorem YS_pos : ∀ y ∈ YS, 0 < y := by decide +kernel
private theorem SHIFTS_eq : YS.map (fun y => y * cop y y) = SHIFTS := by
  simp only [YS, SHIFTS, List.map_append, {', '.join('shifts'+str(k)+'_eq'for k in range(count))}]

noncomputable def Bx : ℕ := orSh 1 ((List.range 32).map fun x => x ^ 4)
def B : ℕ := {bits}
private theorem B_eq :
    (orSh Bx SHIFTS) &&& (2 ^ 1000001 - 1) = B := by decide +kernel

'''
s=s[:a]+data+s[b:]
a=s.index('private theorem B_sound');b=s.index('private theorem shift_sound',a)
s=s[:a]+'''private theorem B_sound (k : ℕ) (h : B.testBit k = true) :
    ∃ x y, 0 < y ∧ x ^ 4 + Nat.totient (y ^ 2) = k := by
  rw [← B_eq, Nat.testBit_and, Bool.and_eq_true, ← SHIFTS_eq] at h
  obtain ⟨v, hv, hvk, hb⟩ := testBit_orSh _ _ _ h.1
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
  have hs := testBit_orSh_one hb
  obtain ⟨x, -, hx⟩ := List.mem_map.mp hs
  have hy0 : 0 < y := YS_pos y hy
  refine ⟨x, y, hy0, ?_⟩
  rw [totient_sq y hy0, totient_eq_cop]
  omega

'''+s[b:]
out=D/'certificate/proofs/oeis-a262982.R2.H1.lean';out.write_text(s)
def blob(x):return hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest()
info={'target':'oeis-a262982.R2.H1','parent_blob':'9978534713fde5eeb51e0754aa81841a7fbb9187','source_git':blob(out.read_bytes()),'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'source_bytes':out.stat().st_size,'unverified':True,'kernel_pending':True,'ordinary_checker':'check_coverage.py','coverage_git':blob((D/'coverage.json').read_bytes()),'author_credit':'YevhenDiachenko0, PR189775, original1198072f'}
(D/'certificate/verification.json').write_text(json.dumps(info,indent=2)+'\n')
assert info['source_bytes']<=524288
# Only extracted closed arithmetic declarations, with actual pinned primitive imports.
pre='prelude\nimport Init.Data.Nat.Bitwise.Basic\nimport Init.Data.Nat.Gcd\nimport Init.Data.List.Basic\nimport Init.TacticsExtra\nimport Init.Omega\n'
common=pre+s[s.index('noncomputable def cop'):s.index('private theorem cop_succ')]+s[s.index('noncomputable def orSh'):s.index('private theorem orSh_cons')]
i=s.index('def ys0');e=s.index('/-- After step',i)
numeric=s[i:e];numeric=re.sub(r'private theorem SHIFTS_eq.*?\n\n','',numeric,flags=re.S)
f=D/'stock-local';f.mkdir(exist_ok=True)
(f/'Arithmetic.lean').write_text((common+numeric).replace('ℕ','Nat'))
check=pre+s[s.index('def B :'):s.index('private theorem B_eq')]
check+=s[s.index('noncomputable def st'):s.index('private theorem st_succ')]
check+=s[s.index('def EX'):s.index('/-! ### Soundness')]
check+=s[s.index('private theorem check1'):s.index('private theorem bit_of_mask')]
(f/'Masks.lean').write_text(check.replace('ℕ','Nat'))
print(info,flush=True)

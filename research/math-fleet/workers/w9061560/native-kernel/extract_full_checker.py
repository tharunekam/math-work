"""Replay the entire shared bit-parallel proof in Lean's core library."""
from pathlib import Path
import re,json,hashlib
d=Path(__file__).resolve().parent;w=d.parent
proofs=sorted((w/'balanced-repaired/proofs').glob('*.lean'))
def shared(s):
 start=s.index('namespace OMA.W315FirstRed')
 last=s.index('  packet_sound fuel tape s ok',s.index('private lemma chunk'))+len('  packet_sound fuel tape s ok')
 return s[start:last]
s=shared(proofs[0].read_text());assert all(shared(p.read_text())==s for p in proofs)
header='''prelude
import Init.Classical
import Init.Data.Fin.Basic
import Init.Data.Nat.Bitwise.Lemmas
import Init.Data.Int.Pow
import Init.Data.Nat.Lemmas
import Init.TacticsExtra
import Init.RCases
import Init.Omega
macro "by_contra" h:ident : tactic => `(tactic| refine Classical.byContradiction (fun $h:ident => ?_))
set_option exponentiation.threshold 1024
'''
aliases='''
abbrev lt_of_lt_of_le {a b c : Nat} := @Nat.lt_of_lt_of_le a b c
abbrev lt_of_le_of_lt {a b c : Nat} := @Nat.lt_of_le_of_lt a b c
abbrev le_trans {a b c : Nat} := @Nat.le_trans a b c
abbrev le_of_lt {a b : Nat} := @Nat.le_of_lt a b
'''
s=s.replace('namespace OMA.W315FirstRed','namespace OMA.W315FirstRed\n'+aliases,1)
s=re.sub(r'\blemma (?!=>)','theorem ',s)
s=re.sub(r'  zify \[hle1, hle2,.*\n  ring', '  rw [Nat.sub_mul]\n  have hk := Nat.mul_le_mul_right K hle2\n  omega',s)
s=s.replace('private theorem packet_sound','theorem packet_sound')
s=s.replace('Nat.testBit_lor','Nat.testBit_or').replace('Nat.testBit_land','Nat.testBit_and')
s=re.sub(r'(?<![.\w])one_mul\b','Nat.one_mul',s)
s=re.sub(r'(?<![.\w])lt_trichotomy\b','Nat.lt_trichotomy',s)
s=re.sub(r'(?m)^( +)set (\w+) :=',r'\1let \2 :=',s)
s=s.replace('  push Not at hno\n','')
s=s.replace('Bool.eq_false_iff.mpr (hno t.val (by omega))','Bool.eq_false_iff.mpr (fun eq => hno ⟨t.val, by omega, eq⟩)')
s=s.replace('conv_lhs => rw','conv => lhs; rw').replace('  conv_lhs =>\n','  conv =>\n    lhs\n')
s=s.replace('(by simp [Nat.pow_succ]))','(by simp [Nat.pow_succ]; omega))')
s=re.sub(r'(theorem le_of_sub_bits[^\n]+?:= by)\n[\s\S]*?(?=theorem bit_shl_sub_self)',r'\1\n  exact Nat.le_of_testBit h\n',s)
out=header+s+'\n#print axioms reject6_sound\n#print axioms packet_sound\nend OMA.W315FirstRed\n'
(d/'FullChecker.lean').write_text(out)

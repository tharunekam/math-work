"""Specialize the source-bound 10^17 bitmap computation to literal basis integers."""
from pathlib import Path
import hashlib,json,re,sys
src,dst,core=map(Path,sys.argv[1:4])
data=src.read_bytes()
git=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
assert git(data)=="57ec64549092a7f45ca561e0f061eb84990d7d0f"
text=data.decode()
pat=r"\(0x([0-9a-f]+) \* \(\(2\^(\d+)-1\) / \(2\^(\d+)-1\)\)\) % 2\^(\d+)"
rows=[]
def make_literal(m):
    lo,num,q,lim=int(m[1],16),int(m[2]),int(m[3]),int(m[4])
    assert num%q==0 and lim==14022+q
    v=(lo*((2**num-1)//(2**q-1)))%(2**lim)
    assert v==sum((lo>>j%q&1)<<j for j in range(lim))
    rows.append([q,lim])
    return hex(v)
text,n=re.subn(pat,make_literal,text)
assert n==74 and len({x[0] for x in rows})==74
frm=text.index("private def basisRowFast")
to=text.index("def verified (r",frm)
defs="""private def shiftedRow (e : BasisPattern) (r : ℕ) : ℕ :=
  e.basis >>> ((e.inv*r)%e.q)

private theorem shiftedRow_bit {i W : ℕ} (M : ℕ) (e : BasisPattern) (r : ℕ)
    (hi : i < W) : (shiftedRow e r).testBit i = (basisRow M W e r).testBit i := by
  simp only [shiftedRow, basisRow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    hi, decide_true, Bool.true_and]

private def intersectRows (r : ℕ) : List BasisPattern → ℕ → ℕ
  | [], cap => cap
  | e :: es, cap =>
    if cap = 0 then 0 else intersectRows r es (cap &&& shiftedRow e r)

private theorem intersectRows_bit {r i : ℕ} {es : List BasisPattern} {cap : ℕ}
    (hc : cap.testBit i = true) (hr : ∀ e ∈ es, (shiftedRow e r).testBit i = true) :
    (intersectRows r es cap).testBit i = true := by
  induction es generalizing cap with
  | nil => exact hc
  | cons e es ih =>
    have hcap : cap ≠ 0 := by
      intro h
      simp [h] at hc
    rw [intersectRows, if_neg hcap]
    apply ih
    · rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨hc, hr e (by simp)⟩
    · intro v hv
      exact hr v (by simp [hv])

def bitmap (r : ℕ) : ℕ :=
  intersectRows r (tables ++ clips) (2^((bound-r)/stride+1)-1)

"""
text=text[:frm]+defs+text[to:]
text=text.replace('    apply intersection_bit','    apply intersectRows_bit')
text=text.replace('    · intro B hB\n      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hB','    · intro e he')
assert text.count('basisRowFast_eq stride width e r')==2
text=text.replace('basisRowFast_eq stride width e r','shiftedRow_bit stride e r ht')
b=text.encode();assert len(b)<=524288
dst.write_bytes(b)
basic='''import Init
namespace SierpinskiFusedNumerical
structure BasisPattern where
  q : Nat
  mask : Nat
  inv : Nat
  basis : Nat

def basisRow (_M W : Nat) (e : BasisPattern) (r : Nat) : Nat :=
  (e.basis / 2^((e.inv*r)%e.q)) % 2^W

'''
core.write_text(basic+defs[:defs.index('def bitmap')].replace('ℕ','Nat')+'#print axioms shiftedRow_bit\n#print axioms intersectRows_bit\nend SierpinskiFusedNumerical\n')
print(json.dumps({'inputGitBlob':git(data),'candidate':git(b),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'tapes':len(rows),'periodicBits':sum(r[1] for r in rows),'extraSourceBytes':len(b)-len(data),'newOfficialPRs':0},indent=2))

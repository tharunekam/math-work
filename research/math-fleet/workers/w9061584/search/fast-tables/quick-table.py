from pathlib import Path
import re,sys
p=Path(sys.argv[1])
(p/"RangeProof.lean").write_text("import Mathlib\n\nnamespace W9061584.Search\n\n/-- A bounded certificate for each position in a half-open interval. -/\ndef checkedSpan (f : ℕ → Bool) (lo hi : ℕ) : Prop :=\n  ∀ i, lo ≤ i → i < hi → f i = true\n\ntheorem joinSpans {f : ℕ → Bool} {lo mid hi : ℕ}\n    (left : checkedSpan f lo mid) (right : checkedSpan f mid hi) :\n    checkedSpan f lo hi := by\n  intro i hlow hhigh\n  by_cases below : i < mid\n  · exact left i hlow below\n  · exact right i (by omega) hhigh\n\ntheorem singletonSpan {f : ℕ → Bool} {i : ℕ} (h : f i = true) :\n    checkedSpan f i (i+1) := by\n  intro k hl hh\n  have eq : k=i := by omega\n  simpa only [eq] using h\n\nend W9061584.Search\n")
data=(p/"PrimeTableData.lean").read_text().replace("import W9061584.Evaluator","import W9061584.Evaluator\nimport W9061584.RangeProof")
data=data.replace("def entryOK (i : ℕ)","def smallPrimorial : ℕ := 267064515689275851355624017992790\n\nset_option maxRecDepth 4096 in\nprivate theorem small_divides : ∀ p : Fin 84, p.val.Prime → p.val ∣ smallPrimorial := by\n  decide +kernel\n\ndef primeScreen (p : ℕ) : Bool :=\n  if p ≤ 83 then decide p.Prime else decide (p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1)\n\ntheorem primeScreen_sound {p : ℕ} (h : primeScreen p = true) : p.Prime := by\n  by_cases hs : p ≤ 83\n  · simpa [primeScreen,hs] using h\n  have pair : p ≤ 7001 ∧ Nat.gcd p smallPrimorial = 1 := by simpa [primeScreen,hs] using h\n  by_contra bad\n  have hn := Nat.minFac_sq_le_self (show 0 < p by omega) bad\n  have hc : p.minFac ≤ 83 := by\n    by_contra! ht\n    have hbig := (Nat.pow_le_pow_left (show 84 ≤ p.minFac by omega) 2).trans hn\n    norm_num at hbig\n    omega\n  have hprime := Nat.minFac_prime (show p ≠ 1 by omega)\n  have hfac := small_divides ⟨p.minFac, by omega⟩ hprime\n  have h1 : p.minFac ∣ Nat.gcd p smallPrimorial := Nat.dvd_gcd (Nat.minFac_dvd p) hfac\n  rw [pair.2] at h1\n  exact hprime.not_dvd_one h1\n\n"+"def entryOK (i : ℕ)").replace("decide ((primeAt i).Prime ∧","decide (primeScreen (primeAt i) = true ∧")
data=data.replace("end W9061584.Search","theorem span_of_tableRange {f : ℕ → Bool} {a w : ℕ} (h : tableRange f a w = true) :\n    checkedSpan f a (a+w) := by\n  intro i hl hh\n  have hm := tableRange_hit (j := i-a) h (by omega)\n  have eq : a+(i-a) = i := by omega\n  simpa only [eq] using hm\n\nend W9061584.Search\n".rstrip())
(p/"PrimeTableData.lean").write_text(data)
m=p/"PrimeTable.lean"
m.write_text(m.read_text().replace("  exact (of_decide_eq_true h).1","  exact primeScreen_sound (of_decide_eq_true h).1"))
def tree(lo,hi,name,leaf):
    if hi-lo==1:return leaf+" "+name+str(lo)
    mid=(lo+hi)//2
    return "joinSpans ("+tree(lo,mid,name,leaf)+") ("+tree(mid,hi,name,leaf)+")"
path=p/"PrimeTableBlocks.lean"
s=path.read_text()
for kind,name,w,last in [("prime","entryOK",16,900),("cover","lookupOK",32,7001)]:
    n=last//w+1
    a=s.index("private theorem "+kind+"_blocks")
    b=s.index("\n\n",s.index("  simpa only [he] using hm",a))
    s=s[:a]+f"private theorem {kind}_span : checkedSpan {name} 0 {n*w} :=\n  "+tree(0,n,kind,"span_of_tableRange")+f"\n\ntheorem {kind}_valid {{i : ℕ}} (hi : i ≤ {last}) : {name} i = true :=\n  {kind}_span i (Nat.zero_le _) (by omega)"+s[b:]
path.write_text(s)
path=p/"ShardNumerics.lean"
s=path.read_text().replace("import W9061584.ShardData","import W9061584.ShardData\nimport W9061584.RangeProof")
n=len(re.findall(r"private theorem stage\d+ :",s))
a=s.index("private theorem allStages : ∀ j")
b=s.index("private theorem cut_eq",a)
s=s[:a]+f"private theorem allStageSpan : checkedSpan stage 0 {n} :=\n  "+tree(0,n,"stage","singletonSpan")+"\n\nprivate theorem allStages (j : ℕ) (hj : j < count) : stage j=true :=\n  allStageSpan j (Nat.zero_le _) (by simpa only [count] using hj)\n\n"+s[b:]
path.write_text(s)

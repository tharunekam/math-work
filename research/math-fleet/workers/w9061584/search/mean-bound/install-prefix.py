#!/usr/bin/env python3
"""Install the prefix AM–GM bound before all continuation and CRT work."""
from pathlib import Path
import sys
root=Path(sys.argv[1])
if not (root/"MeanBound.lean").exists():
    raise SystemExit("apply search/mean-bound/install.py before this prefix guard")
for name in ["Evaluator","Shard"]:
    path=root/(name+".lean")
    s=path.read_text()
    if name=="Evaluator":
        assert s.count("/-- A returns the product of earlier prime powers")==1
        s=s.replace("/-- A returns the product of earlier prime powers","/-- A true result excludes the entire remaining prefix before Euclidean inversion. -/\ndef prefixMeanSkip (a s m lo top : ℕ) (ds : List ℕ) : Bool :=\n  decide ((2*a-s+1)^m*top < (s*m)^m) &&\n    ds.all (fun δ => decide (δ ≤ lo^m))\n\n/-- A returns the product of earlier prime powers",1)
    old="    let top := (limit-1)/a\n    let modl :="
    assert s.count(old)==1
    path.write_text(s.replace(old,"    let top := (limit-1)/a\n    if prefixMeanSkip a s (m+1) (primeAt i) top ds then true else\n    let modl :=",1))
(root/"PrefixMeanSound.lean").write_text(Path(__file__).with_name("PrefixMeanSound.lean").read_text())
path=root/"VerifySound.lean"
s=path.read_text()
marker="    split at accept\n    · have hlow "
a=s.index(marker)
b=s.index("      have htail := tailReject_sound",a)
block=s[a+len("    split at accept\n"):b].splitlines()
block[0]=block[0].replace("    · ","    ",1)
block=[block[0]]+[row[2:] if row else row for row in block[1:]]
witness="\n".join(block)+"\n"
link="""    have excluded := prefixMeanSkip_false tail ds' hmem (by simp) ht hsig
    simp only [List.length_cons] at excluded
    rw [excluded] at accept
    simp only [Bool.false_eq_true,if_false] at accept
    split at accept
    · """
s="import W9061584.PrefixMeanSound\n"+s[:a]+witness+link+s[b+6:]
path.write_text(s)

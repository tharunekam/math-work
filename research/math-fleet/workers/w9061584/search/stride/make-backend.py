#!/usr/bin/env python3
"""Create a separate numerical evaluator with certified sixteen-prime trial-division skips."""
import argparse
from pathlib import Path
import re
import shutil

def replace_once(source,old,new):
    if source.count(old)!=1:
        raise ValueError("original source does not contain exactly one matching definition")
    return source.replace(old,new)

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("modules",type=Path,help="original formal/W9061584 module source tree")
parser.add_argument("destination",type=Path,help="independent output module source tree")
args=parser.parse_args()
if args.modules.resolve()==args.destination.resolve():
    parser.error("supply a separate destination to retain the ordinary evaluator")
data=(args.modules/"SearchData.lean").read_text()
match=re.search(r"def primes : Array ℕ := #\[\s*([\d,\s]+)\s*\]",data)
if match is None:
    raise ValueError("missing explicit prime table")
primes=[int(v) for v in re.findall(r"\d+",match.group(1))]
if len(primes)!=901 or primes[-1]!=7001:
    raise ValueError("unexpected table extent")
from math import prod
words=[prod(primes[i:i+16]) for i in range(0,len(primes),16)]
if any(w.bit_length()>208 for w in words):
    raise ValueError("prime block does not fit its 208-bit field")
blob=sum(w<<(208*i) for i,w in enumerate(words))
helpers=f"""def strideProduct (j : ℕ) : ℕ :=
  (0x{blob:x} >>> (208*j)) % (2^208)

/-- All retained tables are separately certified by StrideSound.field_divides. -/
def primeStride (r i : ℕ) : ℕ :=
  if i%16=0 ∧ i+16 ≤ primes.size ∧ Nat.gcd r (strideProduct (i/16))=1 then 16 else 1

"""
evaluator=(args.modules/"Evaluator.lean").read_text()
evaluator=replace_once(evaluator,"/-- zero denotes a certified exhaustion",helpers+"/-- zero denotes a certified exhaustion")
evaluator=replace_once(evaluator,"else smallFactor r m f (i+1)","else smallFactor r m f (i+primeStride r i)")
sound=(args.modules/"SmallSound.lean").read_text()
sound=replace_once(sound,"import W9061584.TailLink","import W9061584.TailLink\nimport W9061584.StrideSound")
old="""      apply ih (i+1) _ v hv
      intro j hj
      by_cases he : j=i
      · subst j
        intro h
        exact hm (Nat.mod_eq_zero_of_dvd (h ▸ hd))
      · exact before j (by omega)"""
new="""      apply ih (i+primeStride r i) _ v hv
      have hp : 1 < p := by
        have two : 2 ≤ primeAt 0 := by decide +kernel
        have hb := (barrier 0 (by omega) two).2
        omega
      exact stride_before hd hp before hm"""
sound=replace_once(sound,old,new)
args.destination.mkdir(parents=True,exist_ok=True)
for original in args.modules.glob("*.lean"):
    shutil.copyfile(original,args.destination/original.name)
(args.destination/"Evaluator.lean").write_text(evaluator)
(args.destination/"SmallSound.lean").write_text(sound)
shutil.copyfile(Path(__file__).with_name("StrideSound.lean"),args.destination/"StrideSound.lean")

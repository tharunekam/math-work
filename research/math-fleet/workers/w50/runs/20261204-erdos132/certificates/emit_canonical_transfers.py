"""Emit the selected-base transfers using only each normalized mask's positive rows."""
import argparse
import json
from pathlib import Path

from emit_canonical_masks import mask_record


def numbers(xs):
    return "[" + ", ".join(map(str,xs)) + "]"


def colour_function(values):
    return "fun c => match c.val with " + " ".join(f"| {i} => {j}" for i,j in enumerate(values[:3])) + f" | _ => {values[3]}"


def write_module(index, base, mask):
    key, normalized = mask_record(base,mask)
    normal = [i for i in range(1024) if (normalized>>i)&1]
    raw = [i for i in range(1024) if (mask>>i)&1]
    pal = list(dict.fromkeys(base))
    pal.extend(c for c in "0123" if c not in pal)
    to_name = [pal.index(str(i)) for i in range(4)]
    back_name = list(map(int,pal))
    mod = f"CanonicalFilter{index}"
    return f"""module
public import CanonicalTable
public import CanonicalMaskTransfer
public section
namespace Erdos132.Coverage.{mod}
open CanonicalRestriction CanonicalMasks CanonicalTable CanonicalMaskTransfer
set_option maxRecDepth 32768
set_option maxHeartbeats 0
@[expose] def base : List Colour := {numbers(map(int,base))}
@[expose] def normal : List Nat := {numbers(normal)}
@[expose] def raw : List Nat := {numbers(raw)}
@[expose] def forward : Colour → Colour := {colour_function(to_name)}
@[expose] def inverse : Colour → Colour := {colour_function(back_name)}
theorem names : ∀ c, (alphabet [] base).idxOf c = (forward c).val := by decide
theorem left : ∀ c, inverse (forward c) = c := by decide
theorem lookup : table (key base []).1 = some normal := by decide
theorem mask_table : normal.all (fun y => ({mask} : Nat).testBit (back inverse y)) = true := by decide
theorem list_table : normal.all (fun y => decide (back inverse y ∈ raw)) = true := by decide
theorem bit (f : Fin 5 → Colour) (h : permits table base (List.ofFn f) = true) :
    ({mask} : Nat).testBit (encodeRow 5 f) = true :=
  raw_of_permitted table base normal forward inverse (Nat.testBit {mask})
    names left lookup mask_table f h
theorem mem (f : Fin 5 → Colour) (h : permits table base (List.ofFn f) = true) :
    encodeRow 5 f ∈ raw :=
  of_decide_eq_true (raw_of_permitted table base normal forward inverse (fun y => decide (y ∈ raw))
    names left lookup list_table f h)
end Erdos132.Coverage.{mod}
#print axioms Erdos132.Coverage.{mod}.bit
#print axioms Erdos132.Coverage.{mod}.mem
"""


def root(record, ids):
    r, n = record["root"],record["sites"]
    tests = record["tests"]
    lo,hi={6:(5470,5506),7:(5507,5520),8:(5521,5524)}[n]
    ns = "CanonicalRoot"+str(r)
    replay="SignatureReplay"+str(r)
    pairs=[("CanonicalFilter"+str(ids[t["base"]]),t["sites"]) for t in tests]
    interp = lambda v: "fun (i : Fin 5) => match i.val with "+" ".join(f"| {i} => ({k} : Fin {n})" for i,k in enumerate(v[:4])) + f" | _ => ({v[4]} : Fin {n})"
    lines=["module","public import CanonicalScope","public import "+replay]+["public import "+s for s in dict.fromkeys(nm for nm,_ in pairs)]
    lines+=["public section","namespace Erdos132.Coverage."+ns,
       "open CanonicalMasks CanonicalTable CanonicalRestriction Catalogue",
       "set_option maxRecDepth 32768","set_option maxHeartbeats 0"]
    for i,(name,sel) in enumerate(pairs):
        lines += [f"@[expose] def scope{i} : Fin 5 → Fin {n} := "+interp(sel)]
    lines += [f"theorem classify (f : Fin {n} → Colour)"]
    for i,(name,_) in enumerate(pairs):
        lines += [f"    (h{i} : permits table {name}.base (List.ofFn (f ∘ scope{i})) = true)"]
    lines += [f"    : ∃ (j : Id) (w : Nat), {lo} ≤ j.val ∧ j.val ≤ {hi} ∧ sites j = {n+1} ∧",
              f"        RootValid {n+1} {n} (codes ({r} : Id)) (encodeRow {n} f) (codes j) w := by",
              f"  apply {replay}.classify f",
              f"  · exact {pairs[0][0]}.mem (f ∘ scope0) h0"]
    if len(pairs)==1:
        lines+=["  · rfl"]
    else:
        bits = [f"{name}.bit (f ∘ scope{i}) h{i}" for i,(name,_) in enumerate(pairs) if i]
        # Match the explicit projections in the replay before simplifying the boolean conjunction.
        chain="true"
        for i in reversed(range(1,len(pairs))):
            mask=int(record["_filter_map"][tests[i]["base"]],16)
            chain=f"(({mask} : Nat).testBit (encodeRow 5 (f ∘ scope{i})) && {chain})"
        lines+=["  · change "+chain+" = true","    simp only ["+", ".join(bits)+", Bool.true_and]"]
    for i,(name,_) in enumerate(pairs):
        lines += [f"theorem independent{i} : ∀ a b, scope{i} a = scope{i} b → a = b := by decide",
                  f"theorem base{i} : CanonicalScope.base {n} (codes ({r} : Id)) scope{i} = {name}.base := by decide"]
    lines += [f"theorem step : CanonicalScope.Step {n} (codes ({r} : Id)) {lo} {hi} := by",
              "  intro f safe", "  apply classify f"]
    for i,_ in enumerate(pairs):
        lines += [f"  · rw [← base{i}]", f"    exact safe scope{i} independent{i}"]
    lines+=["end Erdos132.Coverage."+ns,f"#print axioms Erdos132.Coverage.{ns}.classify",f"#print axioms Erdos132.Coverage.{ns}.step"]
    return "\n".join(lines)+"\n"


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate",type=Path);ap.add_argument("out",type=Path)
    args=ap.parse_args();args.out.mkdir(exist_ok=True,parents=True)
    doc=json.loads(args.certificate.read_bytes())
    ids={b:i for i,b in enumerate(sorted(doc["filters"]))}
    for base,i in ids.items():
        (args.out/f"CanonicalFilter{i}.lean").write_text(write_module(i,base,int(doc["filters"][base],16)))
    for rec in doc["records"]:
        rec["_filter_map"]=doc["filters"]
        (args.out/f"CanonicalRoot{rec['root']}.lean").write_text(root(rec,ids))
    print(f"generated {len(ids)} positive-only filter transfers and {len(doc['records'])} rooted classifiers",flush=True)


if __name__=="__main__":
    main()

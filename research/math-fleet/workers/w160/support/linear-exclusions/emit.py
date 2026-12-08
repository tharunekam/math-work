"""Generate direct Lean contradictions for all sub-supports of 13 maximal masks."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys

W = Path("evidence/research/math-fleet/workers/w160/vega16")
OUT = Path(sys.argv[1]) if len(sys.argv)>1 else Path("ExcludedSupports.lean")


def vertex(i):
    return f"(.inl ({i} : Fin 8))" if i < 8 else f"(.inr ({i-8} : Fin 8))"


def right(terms):
    result = terms[-1]
    for term in reversed(terms[:-1]):
        result = f"{term} + ({result})"
    return result


def flat(f):
    return "(" + right([f(i) for i in range(8)]) + ") + (" + right([f(i) for i in range(8,16)]) + ")"


def main():
    audit = json.loads((W/"graph-audit.json").read_bytes())
    indie = audit["maximal_independent_masks"]
    certs = json.loads((W/"support-feasibility.json").read_bytes())
    reject = certs["rejected_supports_and_dual_indices"]
    maxima = [(m,k) for m,k in reject if all(n==m or m&n!=m for n,_ in reject)]
    assert len(indie)==30 and len(maxima)==13 and len(reject)==108
    assert all(all(not((s>>i&1) and (s>>j&1)) for i,j in audit["edges"]) for s in indie)
    masks=[r[0] for r in maxima]
    assert all(any(m&top==m for top in masks) for m,_ in reject)
    raw_list=lambda vals: "#[" + ", ".join(map(str,vals)) + "]"
    lines=["import W160Mask", "", "namespace W160ExcludedSupports", "open W160VegaRounding", "open scoped BigOperators", "",
           "set_option maxHeartbeats 4000000", "set_option maxRecDepth 10000", "",
           "def slot : V → ℕ", "  | .inl p => p.val", "  | .inr t => 8 + t.val", "",
           "def supported (m : ℕ) (w : V → ℝ) : Prop :=", "  ∀ v, 0 < w v → m.testBit (slot v) = true","",
           "def excludedMasks : Array ℕ := "+raw_list(masks),
           "private def independentMasks : Array ℕ := "+raw_list(indie), "",
           "private def vertices (m : ℕ) : Finset V :=", "  Finset.univ.filter (fun v => m.testBit (slot v) = true)", "",
           "private theorem certified_independent : ∀ (k : Fin 30) (x : V), x ∈ vertices (independentMasks[k.val]!) →",
           "    ∀ (y : V), y ∈ vertices (independentMasks[k.val]!) → ¬adj x y := by decide +kernel", "",
           "structure Hypotheses (w : V → ℝ) : Prop where",
           "  nonnegative : ∀ i, 0 ≤ w i", "  normalized : (∑ i, w i) = 1",
           "  core : 1/2 < ∑ p : Fin 8, w (.inl p)",
           "  crown : w (.inr 0) + w (.inr 2) + w (.inr 4) + w (.inr 7) ≤",
           "    w (.inr 1) + w (.inr 3) + w (.inr 5) + w (.inr 6)",
           "  independent : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ z ∈ I, w z) < 2/5","",
           "private theorem sum_eight (f : Fin 8 → ℝ) : (∑ p, f p) =",
           "    "+right([f"f {i}" for i in range(8)])+" := by", "  simp [Fin.sum_univ_succ] <;> rfl", "",
           "private theorem sum_vertices (f : V → ℝ) : (∑ i, f i) =",
           "    "+flat(lambda i:"f "+vertex(i))+" := by", "  rw [Fintype.sum_sum_type, sum_eight, sum_eight]", "",
           "private theorem independent_bound {w : V → ℝ} (h : Hypotheses w) (k : Fin 30) :",
           "    (∑ v, if (independentMasks[k.val]!).testBit (slot v) = true then w v else 0) < 2/5 := by",
           "  simpa only [vertices, Finset.sum_filter] using",
           "    h.independent (vertices (independentMasks[k.val]!)) (certified_independent k)", "",
           "private theorem zero_off {w : V → ℝ} (h : Hypotheses w) {m : ℕ} (cov : supported m w)",
           "    (v : V) (off : m.testBit (slot v) = false) : w v = 0 := by",
           "  refine le_antisymm ?_ (h.nonnegative v)", "  apply le_of_not_gt", "  intro hp",
           "  simpa [off] using cov v hp",""]
    counts={}
    for mask,idx in maxima:
        pairs,beta,_=certs["dual_certificates"][idx]
        y={k:Fraction(v) for k,v in pairs};beta=Fraction(beta)
        ay=sum(y.get(k,0) for k in range(30));assert ay>0 and all(x>=0 for x in y.values())
        z=Fraction(2,5)*ay - Fraction(1,2)*y.get(30,0) + beta
        assert z<=0
        columns=[]
        for i in range(16):
            d=sum(y.get(k,0) for k,c in enumerate(indie) if (c>>i)&1)+beta
            if i<8:d-=y.get(30,0)
            if i in (8,10,12,15):d+=y.get(31,0)
            if i in (9,11,13,14):d-=y.get(31,0)
            columns.append(d)
            if mask>>i&1:assert d>=0
        counts[mask]=dict(dual_index=idx,strict_sum=str(ay),upper=str(z),columns=list(map(str,columns)))
        lines.extend([f"private theorem exclude_{mask} (w : V → ℝ) (h : Hypotheses w) (cov : supported {mask} w) : False := by",
                      "  have norm := h.normalized", "  rw [sum_vertices] at norm"])
        available=["norm"]
        if y.get(30,0):
            lines.extend(["  have heavy := h.core","  rw [sum_eight] at heavy"]);available.append("heavy")
        if y.get(31,0):available.append("h.crown")
        for k in sorted(x for x in y if x<30):
            lines.extend([f"  have b{k} := independent_bound h ({k} : Fin 30)",f"  rw [sum_vertices] at b{k}",
                         "  change "+flat(lambda i:("w "+vertex(i)) if indie[k]>>i&1 else "0")+f" < 2/5 at b{k}"])
            available.append(f"b{k}")
        for i,c in enumerate(columns):
            if mask>>i&1:
                if c>0:available.append("h.nonnegative "+vertex(i))
            elif c<0:
                lines.append(f"  have zero{i} := zero_off h cov {vertex(i)} (by decide +kernel)")
                available.append(f"zero{i}")
            elif c>0:
                available.append("h.nonnegative "+vertex(i))
        lines.extend(["  linarith only ["+", ".join(available)+"]",""])
    lines.extend(["theorem impossible_on_registered_support (k : Fin 13) (w : V → ℝ) (h : Hypotheses w)",
                  "    (cov : supported (excludedMasks[k.val]!) w) : False := by","  fin_cases k"])
    lines.extend(f"  · exact exclude_{m} w h cov" for m in masks)
    lines.extend(["", "theorem registered_contradiction (k : Fin 13) (w : V → ℝ)",
                  "    (hw : ∀ z, 0 ≤ w z) (hn : (∑ z, w z) = 1)",
                  "    (hcore : 1/2 < ∑ p : Fin 8, w (.inl p))",
                  "    (hcrown : w (.inr 0) + w (.inr 2) + w (.inr 4) + w (.inr 7) ≤",
                  "      w (.inr 1) + w (.inr 3) + w (.inr 5) + w (.inr 6))",
                  "    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬adj x y) → (∑ z ∈ I, w z) < 2/5)",
                  "    (cov : supported (excludedMasks[k.val]!) w) : False :=",
                  "  impossible_on_registered_support k w ⟨hw, hn, hcore, hcrown, hind⟩ cov",
                  "", "end W160ExcludedSupports"])
    source="\n".join(lines)+"\n"
    OUT.write_text(source)
    all_covered=[m for m in range(65536) if any(m&top==m for top in masks)]
    coarse=lambda m: bool(m&255) and all(m&q for q in (0x300,0x1800,0x4200,0x9000))
    ten=json.loads((W/"ten/registered-supports-920/all-induced-homomorphisms/certificate.json").read_bytes())["positive"]
    circle=json.loads((W/"circular/support-extension.json").read_bytes())["maximalHomomorphisms"]
    remaining=[m for m in all_covered if coarse(m) and not any(m&v["mask"]==m for v in ten+circle)]
    assert len(all_covered)==18912 and sum(map(coarse,all_covered))==5528 and len(remaining)==15
    receipt=dict(masks=masks,positive_dual_rows=counts,implicit_supports=len(all_covered),coarse_supports=sum(map(coarse,all_covered)),
                 residual_masks=remaining,lean_source_sha256=hashlib.sha256(source.encode()).hexdigest())
    (OUT.parent/"linear-census.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps({k:v for k,v in receipt.items() if k!="positive_dual_rows"}))


if __name__ == "__main__":
    main()

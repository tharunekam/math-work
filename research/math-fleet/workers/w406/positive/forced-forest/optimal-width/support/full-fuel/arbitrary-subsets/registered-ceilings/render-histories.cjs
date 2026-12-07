"use strict";

function render(data) {
  const ls = ["import MathFleet.W406.CutoffSuffix",
    "import MathFleet.W406.LucasArithmetic.PrimalityAPI", "",
    "/-! Complete arithmetic continuations for the registered prime-191, 257 and 281",
    "arms of TheBarLab's finite-43 recurrence, with W43/W36 and W114's original",
    "states. Each consumes the 41 remaining levels while keeping D strictly",
    "below twiceK. The first prime in a Lean word is the newest one. -/", "",
    "namespace MathFleet.W406.FullFuel.SharpChildren",
    "open Finset MathFleet.W406.RegisteredEndpoint MathFleet.W406.TraceRatio",
    "open MathFleet.W406.PrimeCertificates", "",
    "set_option maxRecDepth 65536", "set_option maxHeartbeats 15000000", "",
    "private theorem p2 : Nat.Prime 2 := Nat.prime_two"];
  for (const {n,witness,factors} of data.certs.filter(r=>r.n!==2)) {
    const list=factors.reduceRight((out,q)=>"⟨p"+q+", "+out+"⟩","True.intro");
    ls.push("private theorem p"+n+" : Nat.Prime "+n+" :=",
      "  certify_of_checks "+n+" "+witness+" ["+factors.join(",")+"] "+list+" (by decide +kernel)");
  }
  ls.push("", "private def s0 := start", "private def w0 : List Nat := []",
    "private theorem r0 : Run s0 w0 := .root", "");
  const bases = new Map(), tails = new Map();
  for (const [i,r] of data.rows.entries()) {
    if (r.parent===null) continue;
    const j=r.parent, U=r.ordinary.length ? "{"+r.ordinary.join(",")+"}" : "∅";
    const args="(k := "+r.k+") (j := "+r.j+") (U := "+U+")";
    ls.push("private def s"+i+" := next s"+j+" "+r.prime+" "+r.k+" "+r.j+" ("+U+" : Finset Nat)");
    if(r.remaining>=41) {
      ls.push("private def w"+i+" := "+r.prime+" :: w"+j,
        "private theorem r"+i+" : Run s"+i+" w"+i+" :=",
        "  Run.step "+args+" r"+j+" p"+r.prime+" (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)");
      if(r.remaining===41) {
        bases.set(r.prime,i);
        tails.set(i,i);
        ls.push("def base"+r.prime+" := s"+i, "def prefix"+r.prime+" := w"+i,
          "private def t"+i+" : List Nat := []",
          "private theorem h"+i+" : Tail s"+i+" s"+i+" t"+i+" := .nil", "",
          "theorem coordinates"+r.prime+" : base"+r.prime+".remaining = 41 ∧ base"+r.prime+".floor = "+r.prime,
          "    ∧ base"+r.prime+".threes = 0 ∧ base"+r.prime+".scale = 2^"+r.exponent,
          "    ∧ base"+r.prime+".support = ({"+r.X.join(",")+"} : Finset Nat) := by decide +kernel");
      }
    } else {
      const b=tails.get(j);
      if(b===undefined)throw Error("Lost registered continuation root");
      tails.set(i,b);
      ls.push("private def t"+i+" := "+r.prime+" :: t"+j,
        "private theorem h"+i+" : Tail s"+b+" s"+i+" t"+i+" :=",
        "  Tail.step "+args+" h"+j+" p"+r.prime+" (by decide +kernel)",
        "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)");
    }
    ls.push("");
  }
  const families=new Map();
  for(const {branch,example,threshold,leaf} of data.full) {
    const b=bases.get(branch), name=branch+"_"+example;
    if(tails.get(leaf)!==b)throw Error("Wrong endpoint for "+branch);
    if(!families.has(branch))families.set(branch,[]);
    families.get(branch).push(name);
    ls.push("private def word"+name+" := t"+leaf,
      "private theorem complete"+name+" : word"+name+".length = 41 ∧ s"+leaf+".remaining = 0",
      "    ∧ s"+leaf+".floor = "+threshold+" ∧ s"+leaf+".scale < twiceK s"+leaf+".threes s"+leaf+".support := by",
      "  decide +kernel", "",
      "private theorem crossing"+name+" (W : Position → Prop) (live : W base"+branch+")",
      "    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) :",
      "    WithinTail prefix"+branch+" (EdgeLoss W) word"+name+" :=",
      "  Tail.edge_loss r"+b+" live h"+leaf+" complete"+name+".2.2.2 (zero _ rfl)", "");
  }
  for(const [branch,names] of families){
    ls.push("def words"+branch+" : List (List Nat) := ["+names.map(n=>"word"+n).join(",")+"]",
      "theorem distinct"+branch+" : words"+branch+".length = "+names.length+" ∧ words"+branch+".Nodup := by decide +kernel", "",
      "theorem crossings"+branch+" (W : Position → Prop) (live : W base"+branch+")",
      "    (zero : ∀ s : Position, s.remaining = 0 → ¬ W s) {word : List Nat}",
      "    (member : word ∈ words"+branch+") : WithinTail prefix"+branch+" (EdgeLoss W) word := by",
      "  simp only [words"+branch+", List.mem_cons, List.not_mem_nil, or_false] at member",
      "  rcases member with "+names.map(()=>"rfl").join(" | "));
    for(const n of names)ls.push("  · exact crossing"+n+" W live zero");
    ls.push("", "#print axioms coordinates"+branch, "#print axioms distinct"+branch,
      "#print axioms crossings"+branch, "");
  }
  ls.push("end MathFleet.W406.FullFuel.SharpChildren","");
  return ls.join("\n");
}
if(require.main===module)process.stdout.write(render(require("./histories.json")));
module.exports={render};
"use strict";

function renderForcedPrices(report) {
  const rows = report.states.filter(row => row.proof);
  const byKey = new Map(rows.map((row, i) => [row.key, i]));
  const fin = xs => xs.length ? "{" + xs.join(",") + "}" : "∅";
  const priced = [];
  const primeLabels = new Set();
  const branch = new Map();
  const lookup = new Map();
  const names = new Map();
  const seed = {level:46, b:43, c:2, D:1n<<24n, X:[13,19,31,43]};
  const steps = [{s:seed, name:0}];
  function follow(previous,p) {
    const key = previous.name + "/" + p;
    if(lookup.has(key))return lookup.get(key);
    const s = previous.s;
    let value = p+1, k = 0, j = 0;
    while(value%2===0){value/=2;k++}
    while(value%3===0){value/=3;j++}
    const used = s.X.filter(q=>{if(value%q!==0)return false;value/=q;return true});
    if(value!==1 || j>s.c || p<=s.b)throw Error("Invalid edge "+key);
    const next = {level:s.level-1,b:p,c:s.c-j,D:s.D << BigInt(k),X:s.X.filter(q=>!used.includes(q)).concat(p)};
    const state = {s:next,parent:previous.name,name:steps.length,k,j,used};
    lookup.set(key,state);steps.push(state);primeLabels.add(p);
    return state;
  }
  const chains = [];
  for(const [b,words] of Object.entries(report.byBranch)){
    let initial=steps[0];
    for(const p of [47,61,127,151,Number(b)])initial=follow(initial,p);
    branch.set(b,initial);
    for(const ex of words){
      const chain = ex.steps.slice(0,-1).map(k=>byKey.get(k));
      let at=initial;
      for(const ix of chain){
        const row=rows[ix],s=at.s;
        if(s.b!==Number(row.state.floor) || String(s.D)!==row.state.scale ||
           JSON.stringify(s.X.map(String))!==JSON.stringify(row.state.factors))
          throw Error("Wrong predecessor for "+row.key);
        if(names.has(ix)&&names.get(ix)!==at.name)throw Error("Ambiguous predecessor");
        names.set(ix,at.name);
        at=follow(at,Number(row.next));
      }
      if(!chain.length || chains.some(c=>c.branch===b && c.end===at.name))continue;
      chains.push({branch:b,end:at.name,length:chain.length,rows:chain});
    }
  }
  rows.forEach((r,i)=>{
    const {q,mersenne,charges}=r.proof, X=fin(r.state.factors);
    const ms=2**mersenne-1;
    primeLabels.add(ms);
    for(const a of charges)primeLabels.add(Number(a.q));
    const terms=charges.map(a=>"(2/("+a.q+"-1):ℚ)").join(" + ");
    const lines=[
      "theorem cutoff"+i+" {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ}",
      "    (row : Bounds "+r.state.floor+" 0 "+r.state.scale+" "+X+" z H e cost rate) : "+q+" < z := by",
      "  have tail (small : z ≤ "+q+") : (8/(3*((2:ℚ)^"+mersenne+"-2))) ≤ 8/(3*((2:ℚ)^e-2)) :=",
      "    mersennePrice (m:="+mersenne+") row (le_trans small (by decide +kernel)) p"+ms+" (by decide +kernel)",
      "  have charge (small : z ≤ "+q+") : "+terms+" ≤ (0:ℚ)*rate + ∑ f∈("+X+":Finset ℕ),cost f := by",
      "    have nonnegative := cost_nonnegative row"
    ];
    for(const x of r.state.factors)lines.push("    have h"+x+" := nonnegative "+x+" (by decide)");
    for(const a of charges)lines.push(
      "    have a"+a.q+" := ForcedPrice.horizonFree (k:="+a.k+") (j:=0) (q:="+a.q+") (U:="+fin(a.U)+")",
      "      row (by decide) (by decide) (by decide) (by decide +kernel) (le_trans small (by decide))",
      "      p"+a.q+" (Or.inr ⟨"+a.U[0]+",by decide⟩)");
    const names=charges.map(a=>"a"+a.q);
    lines.push("    norm_num [Finset.sum_insert] at "+names.join(" ")+" ⊢",
      "      <;> linarith only ["+r.state.factors.map(x=>"h"+x).concat(names).join(",")+"]",
      "  exact cutoffFromBudget row tail charge (by decide +kernel)","");
    priced.push(lines.join("\n"));
  });
  const ls=[
    "import MathFleet.W406.PricedChildren","import MathFleet.W406.NecessaryCutoff","",
    "/-! Mandatory priced steps in TheBarLab's registered prime-127 children. The",
    "initial states and the disjoint-price method are from W43/W36 and W114. -/","",
    "namespace MathFleet.W406.FullFuel.ForcedSharpPrefixes",
    "open Finset MathFleet.W114 MathFleet.W406.RegisteredEndpoint MathFleet.W406.ForcedForest",
    "set_option maxRecDepth 32768","set_option maxHeartbeats 8000000","",
    "private theorem cost_nonnegative {b c D z H e : ℕ} {X : Finset ℕ} {cost : ℕ → ℚ} {rate : ℚ}",
    "    (row : Bounds b c D X z H e cost rate) : ∀ f ∈ X, 0 ≤ cost f := by",
    "  obtain ⟨_,high,_,_,floor,_,_,_,_⟩ := row",
    "  have den : (0:ℚ) < (H:ℚ)-1 := by",
    "    apply sub_pos.mpr",
    "    exact_mod_cast (show (1:ℕ) < H by omega)",
    "  exact fun f member => (div_nonneg (by norm_num) den.le).trans (floor f member)","",
    "private theorem impossible_cut {p : ℕ} {ps : List ℕ} {s : Position} (path : Run s ps)",
    "    (large : ∀ {z H e : ℕ} {cost : ℕ → ℚ} {rate : ℚ},",
    "      Bounds s.floor s.threes s.scale s.support z H e cost rate → p < z) : ¬ PricedCut p ps := by",
    "  rintro ⟨t, witness, _, ⟨z,H,e,cost,rate,bounds,edges⟩, upper⟩",
    "  have same := witness.evaluates.symm.trans path.evaluates",
    "  subst t",
    "  exact (Nat.not_le_of_gt (large bounds)) (upper z edges)",""
  ];
  for(const label of [...primeLabels].sort((a,b)=>a-b))ls.push("private theorem p"+label+" : Nat.Prime "+label+" := by decide +kernel");
  ls.push("","private def s0 := start","private def w0 : List Nat := []","private theorem r0 : Run s0 w0 := .root","");
  for(const r of steps.slice(1)){
    const p=r.s.b, n=r.name, t=r.parent, u=fin(r.used);
    ls.push("private def s"+n+" := next s"+t+" "+p+" "+r.k+" "+r.j+" ("+u+" : Finset ℕ)",
      "private def w"+n+" := "+p+" :: w"+t,
      "private theorem r"+n+" : Run s"+n+" w"+n+" :=",
      "  .step (k:="+r.k+") (j:="+r.j+") (U:="+u+") r"+t+" p"+p+" (by decide +kernel)",
      "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)","");
  }
  ls.push(...priced);
  rows.forEach((row,i)=>{
    const j=names.get(i),s=steps[j].s;
    ls.push("private theorem excluded"+i+" : ¬ PricedCut "+row.next+" w"+j+" := by",
      "  apply impossible_cut r"+j,"  intro z H e cost rate row",
      "  have factors : s"+j+".support = ("+fin(s.X)+" : Finset ℕ) := by decide +kernel",
      "  rw [factors] at row","  exact cutoff"+i+" row","");
  });
  ls.push("private theorem retain_later {base old : List Nat} {test : Nat → List Nat → Prop}",
    "    (clear : ¬ WithinTail base test old) : ∀ {rest : List Nat},",
    "    WithinTail base test (rest ++ old) → WithinTail (old ++ base) test rest := by",
    "  intro rest","  induction rest with",
    "  | nil => exact fun hit => (clear hit).elim",
    "  | cons p ps ih =>",
    "    intro hit","    rcases hit with here | later",
    "    · exact Or.inl (by simpa only [List.append_assoc] using here)",
    "    · exact Or.inr (ih later)","");
  for(const chain of chains) {
    const b=chain.branch,n=chain.length,label=b+"_"+n;
    const order=[...chain.rows].reverse(), suffix=order.map(i=>rows[i].next);
    const parent=branch.get(b).s, left=41-n, count=report.byBranch[b].filter(
      ex=>JSON.stringify(ex.steps.slice(0,-1).map(key=>byKey.get(key)))===JSON.stringify(chain.rows)).length;
    ls.push("def first"+label+" : List Nat := ["+suffix.join(",")+"]",
      "def tails"+label+" : List (List Nat) := SharpChildren.words"+b+".filterMap (fun word =>",
      "  if word.drop "+left+" = first"+label+" then some (word.take "+left+") else none)","",
      "theorem inventory"+label+" : tails"+label+".length = "+count+" ∧ tails"+label+".Nodup ∧",
      "    tails"+label+".all (fun rest => decide ((rest ++ first"+label+") ∈ SharpChildren.words"+b+")) = true := by",
      "  decide +kernel","",
      "private theorem noCut"+label+" : ¬ WithinTail SharpChildren.prefix"+b+" PricedCut first"+label+" := by",
      "  intro hit");
    for(const ix of order)ls.push("  rcases hit with here | hit","  · exact excluded"+ix+" here");
    ls.push("  exact hit","",
      "/-- Every witness forces a later priced cutoff on all "+count+" listed histories. -/",
      "theorem priced_after"+label+" (witness : HasWitness 41 "+b+" 0 "+String(parent.D)+" ("+fin(parent.X)+" : Finset Nat))",
      "    {rest : List Nat} (member : rest ∈ tails"+label+") :",
      "    WithinTail (first"+label+" ++ SharpChildren.prefix"+b+") PricedCut rest := by",
      "  have selected := List.all_eq_true.mp inventory"+label+".2.2 rest member",
      "  have full : rest ++ first"+label+" ∈ SharpChildren.words"+b+" := of_decide_eq_true selected",
      "  exact retain_later noCut"+label+" (SharpChildren.priced"+b+" witness full)","",
      "#print axioms inventory"+label,"#print axioms priced_after"+label,"");
  }
  ls.push("end MathFleet.W406.FullFuel.ForcedSharpPrefixes","");
  return ls.join("\n");
}
if(require.main===module)process.stdout.write(renderForcedPrices(require("./forced-prefixes.json")));
module.exports={renderForcedPrices};

"use strict";
function makeCache(frequencies,N,shift){
 const slots=Array(N).fill(1n);const weights=Array(N).fill(0),rows=Array(N).fill(null);
 const mod=BigInt(N),div=1n<<BigInt(shift);let saved=0,prime_hits=0,composite_hits=0;
 for(const [label,hits,composite]of frequencies.frequent){
   const q=BigInt(label),i=Number((shift?q+q/div:q)%mod);
   if(hits<=weights[i])continue;slots[i]=2n*q+BigInt(composite);weights[i]=hits;rows[i]=[label,hits,composite];
 }
 for(const item of rows)if(item){saved+=item[1];if(item[2])composite_hits+=item[1];else prime_hits+=item[1]}
 return {N,shift,dyadic:div.toString(),slots:slots.map(String),rows,saved,prime_hits,composite_hits,bytes:slots.map(k=>k.toString(16)).join(',').length+2*N};
}
function withExactCache(src, plan){
 const start='private def isComp (q : ℕ) : Bool := or (smallComp q) (w47Residual q)';
 if(src.split(start).length!==2)throw Error("The original classifier appears more than once");
 const entries=plan.slots.map(x=>'0x'+BigInt(x).toString(16));
 let vals=[];for(let i=0;i<entries.length;i+=16)vals.push('  '+entries.slice(i,i+16).join(','));
 const key=plan.shift?'(q+q/'+plan.dyadic+')%'+plan.N:'q%'+plan.N;
 const code=`
/- Each recorded answer is checked with the original proper-factor and Fermat
classifier. The later lookup reuses it only for the identical integer. -/
private def compEntries : Array ℕ := #[
${vals.join(',\n')}]

private def compEntry (i : ℕ) : ℕ := (compEntries[i]?).getD 1
private def compIndex (q : ℕ) : ℕ := ${key}

private def compEntryCorrect (i : ℕ) : Bool :=
  let n := compEntry i
  decide ((n%2 == 1) = w47Residual (n/2))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem compTableCorrect : (List.range ${plan.N}).all compEntryCorrect = true := by
  decide +kernel

private def cachedResidual (q : ℕ) : Bool :=
  let n := compEntry (compIndex q)
  if n/2=q then n%2 == 1 else w47Residual q

private theorem cachedResidual_agrees (q : ℕ) : cachedResidual q = w47Residual q := by
  let i := compIndex q
  let n := compEntry i
  change (if n/2=q then n%2 == 1 else w47Residual q) = w47Residual q
  by_cases h : n/2=q
  · rw [if_pos h]
    have hi : i < ${plan.N} := Nat.mod_lt _ (by decide)
    have checked : compEntryCorrect i = true :=
      List.all_eq_true.mp compTableCorrect i (List.mem_range.mpr hi)
    change decide ((n%2 == 1) = w47Residual (n/2)) = true at checked
    have same : (n%2 == 1) = w47Residual (n/2) := of_decide_eq_true checked
    simpa only [h] using same
  · rw [if_neg h]

private def isComp (q : ℕ) : Bool := or (smallComp q) (cachedResidual q)`;
 let result=src.replace(start,code);
 const proof='  simp only [isComp, Bool.or_eq_true] at h';
 if(result.split(proof).length!==2)throw Error("Missing original soundness proof");
 result=result.replace(proof,'  simp only [isComp, cachedResidual_agrees, Bool.or_eq_true] at h');
 result=result.replaceAll('rankWord','word').replaceAll('rankBranch','branch');
 return result;
}
module.exports={makeCache,withExactCache};

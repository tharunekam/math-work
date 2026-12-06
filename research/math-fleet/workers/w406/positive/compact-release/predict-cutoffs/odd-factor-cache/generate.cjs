"use strict";

function generatePlan(labels, shift, classifier) {
  const rows=labels.map(label=>{
    if(label===null)return "0";
    const odd=BigInt(label);let bits=0n;
    for(let k=0;k<64;k++)if(classifier((odd<<BigInt(k))-1n))bits|=1n<<BigInt(k);
    return ((odd<<64n)+bits).toString();
  });
  const N=rows.length;
  labels.forEach((v,i)=>{
    if(v!==null&&Number((BigInt(v)+(BigInt(v)>>BigInt(shift)))%BigInt(N))!==i)throw Error("Bad odd-factor key");
  });
  return {count:N,shift,labels,rows};
}

function render(src,plan) {
  const size=plan.count,shift=plan.shift,words=plan.rows.map(v=>v==="0"?"0":"0x"+BigInt(v).toString(16));
  const groups=[];for(let i=0;i<words.length;i+=10)groups.push("  "+words.slice(i,i+10).join(","));
  const start=src.indexOf("private def compEntries : Array ℕ"),end=src.indexOf("private def eFor ",start);
  if(start<0||end<0)throw Error("Expected original checked cache section");
  const proof=`
private def compEntries : Array ℕ := #[
${groups.join(",\n")}]

private def oldComposite (q : ℕ) := or (smallComp q) (w47Residual q)
private def wordAt (i : ℕ) : ℕ := (compEntries[i]?).getD 0
private def oddKey (w : ℕ) := Nat.shiftRight w 64
private def answerBit (w k : ℕ) := (Nat.shiftRight w k)%2 == 1
private def rankOf (q : ℕ) := (Nat.xor q (q+1)).log2
private def slot (q k : ℕ) :=
  let d := Nat.shiftRight (q+1) k
  (d+Nat.shiftRight d ${shift})%${size}

private def wordCorrect (i : ℕ) : Bool :=
  let w := wordAt i
  if w=0 then true else (List.range 64).all fun k =>
    decide (answerBit w k = oldComposite (Nat.shiftLeft (oddKey w) k-1))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 120000000 in
private theorem allWords : (List.range ${size}).all wordCorrect = true := by decide +kernel

private def isComp (q : ℕ) : Bool :=
  let k := rankOf q
  let w := wordAt (slot q k)
  if w≠0 ∧ k<64 ∧ Nat.shiftLeft (oddKey w) k=q+1 then answerBit w k else oldComposite q

private theorem compLookup_agrees (q : ℕ) : isComp q = oldComposite q := by
  let k := rankOf q
  let i := slot q k
  let w := wordAt i
  change (if w≠0 ∧ k<64 ∧ Nat.shiftLeft (oddKey w) k=q+1 then answerBit w k else oldComposite q) = _
  split
  · rename_i h
    have hi : i < ${size} := Nat.mod_lt _ (by decide)
    have hw := List.all_eq_true.mp allWords i (List.mem_range.mpr hi)
    change (if w=0 then true else (List.range 64).all (fun t =>
      decide (answerBit w t = oldComposite (Nat.shiftLeft (oddKey w) t-1)))) = true at hw
    rw [if_neg h.1] at hw
    have result : answerBit w k = oldComposite (Nat.shiftLeft (oddKey w) k-1) :=
      of_decide_eq_true (List.all_eq_true.mp hw k (List.mem_range.mpr h.2.1))
    simpa only [h.2.2,Nat.add_sub_cancel] using result
  · rfl

`;
  const out=src.slice(0,start)+proof.trimStart()+src.slice(end);
  const prev="simp only [isComp, cachedResidual_agrees, Bool.or_eq_true] at h";
  if(out.split(prev).length!==2)throw Error("Missing original compositeness soundness consumer");
  return out.replace(prev,"simp only [compLookup_agrees, oldComposite, Bool.or_eq_true] at h");
}
module.exports={generatePlan,render};

"use strict";
const fs = require("node:fs");
const path = require("node:path");
const {buildCertifiedGraph} = require("./emit-certified-graph.cjs");
const {affineOrderTrace} = require("./affine-order-trace.cjs");
function norm(a,n) { return ((a % n) + n) % n; }
function gcd(a,b) {
  while(b !== 0n) [a,b] = [b,a%b];
  return a < 0n ? -a : a;
}
function pow(a,e,n) {
  let r=1n;
  while(e>0n) {
    if(e%2n===1n) r=r*a%n;
    a=a*a%n;
    e/=2n;
  }
  return r;
}
function inverse(a,n) {
  let t=0n, next=1n, r=n, rem=norm(a,n);
  while(rem>0n) {
    const k=r/rem;
    [r,rem]=[rem,r-k*rem];
    [t,next]=[next,t-k*next];
  }
  if(r!==1n) throw Error("noninvertible certificate coefficient");
  return norm(t,n);
}
const out=process.argv[2];
if(!out) throw Error("supply a fresh output directory");
fs.mkdirSync(out,{recursive:true});
const input=JSON.parse(fs.readFileSync(path.join(__dirname,"all28-elementary-certificates.json"),"utf8"));
if(input.certified.length!==56||input.certificate.length!==508||input.unresolved_plus.length!==0) throw Error("incomplete graph");
const graph=buildCertifiedGraph(input.certificate,input.certified,affineOrderTrace,{pow,gcd,inverse},"All28");
for(const [name,body] of Object.entries(graph.files)) fs.writeFileSync(path.join(out,name),body);
const nodes=new Map(graph.targets);
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,"all28-binding.json"),"utf8"));
for(const c of rows){
  const id=String(c.index).padStart(2,"0"),src="TrueProfile"+id,mod="CompleteOutcome"+id;
  const labels=c.labels.map(([i,j])=>[c.p,c.h,i,j]);
  const code=`import ${src}
import ${nodes.get(c.m)}
import ${nodes.get(c.p)}

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.${mod}
open ${src} All28PrimeGraph

theorem root_prime : profile.root.Prime := prime_${c.m}
theorem residual_prime : Nat.Prime ${c.p} := prime_${c.p}

/-- All admissible short-shift primes in the three exact original inputs, in both directions. -/
theorem exact_actual_fiber (h p : ℕ) (offset : h=3 ∨ h=11 ∨ h=27) :
    (p.Prime ∧ Odd p ∧ ∃ i j : ℕ, 1 < i ∧ 1 < j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧
      Nat.fib i+(Nat.fib j)^2 < 9000 ∧ p+Nat.fib i+(Nat.fib j)^2=profile.root^2+h) ↔
      (h=${c.h} ∧ p=${c.p}) := by
  constructor
  · rintro ⟨hp,odd,i,j,hi,hj,_,small,rep⟩
    have hit := complete offset hi hj hp odd rep small
    have same : profile.labels.all (fun q => decide (q.1=${c.p} ∧ q.2.1=${c.h})) = true := by decide +kernel
    obtain ⟨ep,eh⟩ := of_decide_eq_true (List.all_eq_true.mp same (p,h,i,j) hit)
    exact ⟨eh,ep⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨residual_prime,by decide +kernel,${c.labels[0][0]},${c.labels[0][1]},by decide,by decide,
      by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms root_prime
#print axioms residual_prime
#print axioms exact_actual_fiber
end A154258.${mod}
`;
  fs.writeFileSync(path.join(out,mod+".lean"),code);
}
console.log(JSON.stringify({source_nodes:graph.moduleNames.length,proven_inputs:56,exact_positive_outcomes:rows.length}));

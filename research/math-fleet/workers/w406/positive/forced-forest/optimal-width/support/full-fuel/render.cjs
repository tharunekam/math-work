"use strict";
function render(witness) {
  const rows=witness.steps, done=new Map();
  function factor(n) {
    const fs=[];
    for(let d=2;d*d<=n;d+=(d===2?1:2)) while(n%d===0){fs.push(d);n/=d}
    if(n>1)fs.push(n);
    return fs;
  }
  function pow(a,e,n) {let r=1n;a=BigInt(a);e=BigInt(e);n=BigInt(n);while(e){if(e&1n)r=r*a%n;a=a*a%n;e>>=1n}return r}
  function certify(n) {
    if(done.has(n))return;
    if(n===2){done.set(2,{n:2,witness:null,factors:[]});return}
    const factors=factor(n-1);
    if(factors.reduce((p,q)=>p*BigInt(q),1n)!==BigInt(n)-1n)throw Error("Factor product");
    factors.forEach(certify);
    for(let a=2;a<n;a++) {
      if(pow(a,n-1,n)!==1n)continue;
      if(factors.some(q=>pow(a,(n-1)/q,n)===1n))continue;
      done.set(n,{n,witness:a,factors});
      return;
    }
    throw Error("No Lucas witness");
  }
  for(const r of rows)certify(r.p);
  const certs=[...done.values()].sort((a,b)=>a.n-b.n);
  const ls=["import MathFleet.W406.RegisteredEndpoint","import MathFleet.W406.LucasArithmetic.PrimalityAPI","",
    "/-! Full length of a nonterminal arithmetic history from the registered",
    "finite-43 state. TheBarLab supplied the recurrence, W43/W36 the search",
    "and W114 the original checked-arithmetic design. Price and cutoff",
    "conditions restrict this larger arithmetic relation. -/","",
    "namespace MathFleet.W406.FullFuel","open Finset MathFleet.W406.RegisteredEndpoint",
    "open MathFleet.W406.PrimeCertificates MathFleet.W406.TraceRatio","",
    "set_option maxRecDepth 65536","set_option maxHeartbeats 15000000","",
    "private theorem p2 : Nat.Prime 2 := Nat.prime_two"];
  for(const {n,witness,factors} of certs.slice(1)){
    const conj=factors.reduceRight((tail,f)=>"⟨p"+f+", "+tail+"⟩","True.intro");
    ls.push("private theorem p"+n+" : Nat.Prime "+n+" :=",
      "  certify_of_checks "+n+" "+witness+" ["+factors.join(",")+"] "+conj+" (by decide +kernel)");
  }
  ls.push("",
    "inductive NonterminalPrefixes : Position → List Nat → Prop",
    "  | root (strict : start.scale < twiceK start.threes start.support) : NonterminalPrefixes start []",
    "  | step {s : Position} {ps : List Nat} {p k j : Nat} {U : Finset Nat}",
    "      (before : NonterminalPrefixes s ps) (run : Run (next s p k j U) (p :: ps))",
    "      (strict : (next s p k j U).scale < twiceK (next s p k j U).threes (next s p k j U).support) :",
    "      NonterminalPrefixes (next s p k j U) (p :: ps)","",
    "private def s0 := start", "private def w0 : List Nat := []", "private theorem r0 : Run s0 w0 := .root", "private theorem nt0 : NonterminalPrefixes s0 w0 := .root (by decide +kernel)","");
  for(const [i,r] of rows.entries()){
    const n=i+1,U=r.used.length ? "{"+r.used.join(",")+"}" : "∅";
    ls.push("private def s"+n+" := next s"+i+" "+r.p+" "+r.k+" "+r.j+" ("+U+" : Finset Nat)",
      "private def w"+n+" := "+r.p+" :: w"+i,
      "private theorem r"+n+" : Run s"+n+" w"+n+" :=",
      "  Run.step (k := "+r.k+") (j := "+r.j+") (U := "+U+") r"+i+" p"+r.p+" (by decide +kernel) (by decide +kernel)",
      "    (by decide +kernel) (by decide +kernel) (by decide +kernel)",
      "private theorem nt"+n+" : NonterminalPrefixes s"+n+" w"+n+" :=",
      "  NonterminalPrefixes.step (k := "+r.k+") (j := "+r.j+") (U := "+U+") nt"+i+" r"+n+" (by decide +kernel)","");
  }
  ls.push("def fullWord : List Nat := w46","def endpoint : Position := s46",
    "theorem full_path : NonterminalPrefixes endpoint fullWord := nt46",
    "theorem endpoint_empty : endpoint.remaining = 0 := rfl","",
    "theorem nonterminal_at_zero : ∃ (s : Position) (ps : List Nat),",
    "    Run s ps ∧ NonterminalPrefixes s ps ∧ ps.length = 46 ∧ s.remaining = 0 ∧",
    "    s.threes = 0 ∧ s.floor = "+rows[45].p+" ∧ s.scale < twiceK s.threes s.support :=",
    "  ⟨s46, w46, r46, nt46, rfl, rfl, rfl, rfl, by decide +kernel⟩","",
    "#print axioms nonterminal_at_zero","end MathFleet.W406.FullFuel","");
  return {certificates:certs,source:ls.join("\n")};
}
if (require.main === module) {
  const fs = require('node:fs');
  const path = require('node:path');
  const original = JSON.parse(fs.readFileSync(path.join(__dirname, 'arithmetic-witness.json'), 'utf8'));
  const {certificates, source} = render(original);
  fs.writeFileSync(path.join(__dirname, 'FullFuel.lean'), source);
  fs.writeFileSync(path.join(__dirname, 'prime-witnesses.json'), JSON.stringify(certificates,null,2)+'\n');
}

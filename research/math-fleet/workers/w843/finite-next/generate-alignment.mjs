import { readFileSync,writeFileSync } from "node:fs";

function alignmentModule(plan,primes) {
 const {cutoff,length}=plan;
 const profile=k=>`[(5, ${Number(k[1])}), (3, ${Number(k[0])}), (2, 0)]`;
 const ns="Fleet687.Alignment"+cutoff;
 const d=["prelude","import Transport","",
  `/-! Concrete site and residue maps for the complete cutoff-${cutoff} residue partition. -/`,"",
  "namespace "+ns,"","open Fleet687.Weighted","","set_option maxRecDepth 100000","set_option maxHeartbeats 0","",
  `private def spec : Spec := ⟨${JSON.stringify(primes)}, ${length}, ${Math.floor(Math.log2(cutoff))+1}⟩`,""];
 for(const m of plan.translations){
  const name="transfer_"+m.source+"_"+m.target;
  const move=m.sign===1?(m.shift>=0?"n + "+m.shift:"n - "+(-m.shift)):m.shift+" - n";
  const back=m.sign===1?(m.shift>=0?"r + p - "+m.shift+" % p":"r + "+(-m.shift)):m.shift+" + p - r";
  d.push(`/-- All sites and residue classes for source ${m.source} and target ${m.target}. -/`,
   `theorem ${name} : TransportOK spec ${profile(m.source)} ${profile(m.target)}`,
   `    (fun n => ${move}) (fun ${m.sign===1&&m.shift<0?"_p":"p"} r => ${back}) = true := by decide +kernel`,
   "","#print axioms "+name,"");
 }
 d.push("end "+ns,"");return d.join("\n");
}
const [planFile, witnessFile, output] = process.argv.slice(2);
const plan = JSON.parse(readFileSync(planFile)), witness = JSON.parse(readFileSync(witnessFile));
if (plan.cutoff !== witness.cutoff || plan.length !== witness.length+1) throw Error("cutoff or length differs");
writeFileSync(output, alignmentModule(plan,witness.primes));

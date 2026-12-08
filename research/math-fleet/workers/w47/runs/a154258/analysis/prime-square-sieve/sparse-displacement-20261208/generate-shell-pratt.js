"use strict";
function generatePratt(manifest,root,ns){
 if(!/^[A-Za-z]\w*$/.test(ns))throw Error("invalid namespace"); const nodes=manifest.nodes,seen=new Set(),result=["import Mathlib","import KernelPratt","","set_option maxRecDepth 100000","set_option maxHeartbeats 0","","namespace A154258."+ns,""];const bs=e=>"["+e.toString(2).split("").reverse().map(c=>c==="1"?"true":"false").join(",")+"]";
 function visit(p){
 if(seen.has(p))return;const node=nodes[p];if(!node)throw Error("missing "+p);
 if(node.trial){if(BigInt(p)>BigInt(manifest.cutoff))throw Error("too large");result.push(`private theorem p${p} : Nat.Prime ${p} := by norm_num1`,"")}
 else{
  const f=node.factorization,n=BigInt(p),a=BigInt(node.primitive);const ps=[];
  for(const [q,e] of f){visit(q);for(let k=0;k<e;k++)ps.push(q)}
  if(ps.reduce((v,q)=>v*BigInt(q),1n)!==n-1n)throw Error("incomplete factorization"); 
  result.push(`private theorem p${p} : Nat.Prime ${p} := by`,`  apply KernelPratt.prime_of_checked ${p} ${a} [${ps.join(", ")}] (by decide +kernel)`, `  · exact @KernelPratt.power_one ${p} ${a} (${p} - 1) ${bs(n-1n)} (by decide +kernel) (by decide +kernel)`);
  f.forEach(([q],i)=>result.push((i===0?"  · ":"    ")+`have h${q} : (${a} : ZMod ${p}) ^ ((${p} - 1) / ${q}) ≠ 1 :=`, `      @KernelPratt.power_ne_one ${p} ${a} ((${p} - 1) / ${q}) ${bs((n-1n)/BigInt(q))} (by decide +kernel) (by decide +kernel)`));
  result.push("    exact ⟨"+ps.flatMap(q=>["p"+q,"h"+q]).concat(["True.intro"]).join(", ")+"⟩","")
 }seen.add(p)}
 visit(root);result.push(`theorem certified : Nat.Prime ${root} := p${root}`,"","#print axioms certified","","end A154258."+ns,"");return {source:result.join("\n"),nodes:seen.size}}

if (require.main === module) {
  const fs = require("node:fs");
  const [input, root, namespace, dest] = process.argv.slice(2);
  const result = generatePratt(JSON.parse(fs.readFileSync(input,"utf8")),root,namespace);
  fs.writeFileSync(dest,result.source);
  console.log(JSON.stringify({root, namespace, nodes:result.nodes, bytes:Buffer.byteLength(result.source)}));
}
module.exports = {generatePratt};

"use strict";
const fs=require("node:fs");
const path=require("node:path");
const core=require("./grouped-critical-core.cjs");
function replayGrouped(lib, packet){
 const templates=lib.templates();
 if(templates.length!==1034||Object.keys(packet).length!==templates.length)throw Error("wrong census");
 const counts={templates:0,common:0,branched:0,tied_witness_subcases:0,positive_integer_terms:0,largest_multiplier:0,coordinates_verified:0};
 const audit=(weights,n,rows)=>{
  if(!Array.isArray(weights)||!weights.length)throw Error('missing contradiction');
  const seen=new Set(),sum=Array(n).fill(0n);let strict=0n;
  for(const [j,c]of weights){
   if(!Number.isSafeInteger(j)||!Number.isSafeInteger(c)||j<0||j>=rows.length||c<=0||seen.has(j))throw Error('invalid row or multiplier');
   seen.add(j);
   const[mask,multiple,rhs,open]=rows[j],w=BigInt(c);
   for(let h=0;h<n;h++)sum[h]+=w*(BigInt(rhs)-BigInt(10*multiple)*((mask>>BigInt(h))&1n));
   strict+=w*BigInt(open);counts.positive_integer_terms++;counts.largest_multiplier=Math.max(counts.largest_multiplier,c);
  }
  if(strict<=0n||sum.some(x=>x!==0n))throw Error('nonzero signed identity or missing positive strict coefficient');
  counts.coordinates_verified+=n;
 };
 const hist={};
 for(const t of templates){
  const [n,rows,choices]=lib.constraints(t),v=packet[t.key];
  counts.templates++;hist[t.e]=(hist[t.e]||0)+1;
  if(Array.isArray(v)){counts.common++;audit(v,n,rows);continue;}
  if(typeof v!=='object'||v===null||Object.keys(v).length!==choices.length)throw Error('uncovered witness choice');
  counts.branched++;
  for(const [j,row]of choices){counts.tied_witness_subcases++;audit(v[j],n,[...rows,row]);}
 }
 const physicalRows=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
 let original=lib.graph(3),tests=0;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++){
  const physical=k=>k>=8?k:(k%3)*3+Math.floor(k/3);
  if(Number((original[i]>>BigInt(j))&1n)!==((physicalRows[physical(i)]>>physical(j))&1))throw Error('original sixteen-site edge discrepancy');
  tests++;
 }
 let symmetryChecks=0;
 for(let d=3;d<=12;d++){
  const g=lib.graph(d),K=3*d-1;
  const flip=i=>i<K?i:i<K+6?K+(i-K+3)%6:K+13-(i-K);
  const reflect=i=>{
   if(i<K){
    let r=(i%3)*d+Math.floor(i/3),s=(2*d-1-r+K)%K;
    return 3*(s%d)+Math.floor(s/d);
   }
   if(i<K+6)return K+(7-(i-K))%6;
   return K+13-(i-K);
  };
  for(const move of [flip,reflect]){
   const images=g.map((x,i)=>move(i));
   if(new Set(images).size!==g.length||images.some(k=>k<0||k>=g.length))throw Error('symmetry not permutation');
   for(let i=0;i<g.length;i++)for(let j=0;j<g.length;j++){
    if(((g[i]>>BigInt(j))&1n)!==((g[move(i)]>>BigInt(move(j)))&1n))throw Error('symmetry does not preserve edge and nonedge');
    symmetryChecks++;
   }
  }
 }
 if(hist[98]!==722||hist[74]!==312||counts.branched!==252||counts.tied_witness_subcases!==1662||counts.positive_integer_terms!==23137||counts.largest_multiplier!==6)throw Error('unexpected source statistics');
 return {source:"original Vega order and ordinary edge masks",finite_reduced_indices:[3,12],representative_templates:hist,full_source_edge_checks:tests,small_symmetry_pair_checks:symmetryChecks,...counts};
}
const file=path.join(__dirname,"grouped-pure-critical-duals.json");
const packet=JSON.parse(fs.readFileSync(file,"utf8"));
process.stdout.write(JSON.stringify(replayGrouped(core(),packet),null,2)+"\n");

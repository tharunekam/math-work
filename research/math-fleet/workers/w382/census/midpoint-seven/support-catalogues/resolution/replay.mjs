import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
import {coreFormula,resolutionSearch,validatePhysicalEdges,validateResolution,packCoreChains,unpackCoreChains} from "../../../../boundary/central_resolution.mjs";
function crossingEdges(rightCore) {
  const bySupport = new Map();
  for(let step=1;3*step<90;step++){
    for(let start=0;start<45&&start+3*step<90;start++){
      if(start+3*step<45)continue;
      let support=0n,required=0n;
      for(let j=0;j<4;j++){
        const pos=start+j*step;
        if(pos<45)support|=1n<<BigInt(pos);
        else required|=1n<<BigInt(pos-45);
      }
      if((rightCore&required)!==required)continue;
      if(!bySupport.has(support))bySupport.set(support,{mask:Number(support),a:start,d:step});
    }
  }
  const all=[...bySupport.keys()];
  return all.filter(s=>!all.some(t=>s!==t&&(s&t)===t))
    .sort((a,b)=>Number(a-b)).map(s=>bySupport.get(s));
}
function writeDimacs(formula){
  return "p cnf "+formula.variables+" "+formula.rows.length+"\n"+
    formula.rows.map(row=>row.join(" ")+" 0\n").join("");
}
const rows=[0,26,52].flatMap(index=>{
  const path='../part-'+String(index).padStart(3,'0')+'.json';
  return JSON.parse(readFileSync(new URL(path,import.meta.url),'utf8')).rows;
});
const core=Number(process.argv[2]);
const row=rows.find(r=>r.core===core);
assert.ok(row,'unknown six-site support');
const record=JSON.parse(readFileSync(new URL('./data/c'+core+'.json',import.meta.url),'utf8'));
assert.equal(record.core,core);assert.equal(record.demand,21);
assert.deepEqual(record.completions,row.left21);
const edges=crossingEdges(BigInt(core));assert.deepEqual(record.edges,edges);
validatePhysicalEdges(core,edges);
const formula=coreFormula(edges,45,21);
for(const w of record.completions){
  const literals=[];
  for(let i=0;i<45;i++)if(BigInt(w)&(1n<<BigInt(i)))literals.push(-i-1);
  assert.equal(literals.length,21);formula.rows.push(literals);
}
const hash=data=>createHash('sha256').update(data).digest('hex');
const raw=readFileSync(new URL('./data/c'+core+'.varints',import.meta.url));
assert.equal(raw.length,record.bytes);assert.equal(hash(raw),record.sha256);
assert.equal(hash(writeDimacs(formula)),record.dimacs_sha256);
const out=validateResolution(formula,unpackCoreChains(raw));
for(const [k,v]of Object.entries(out))assert.deepEqual(v,record[k]);
if(process.argv.includes('--regenerate')){
  const search=resolutionSearch(formula,200000);assert.ok(search.chains);
  assert.equal(hash(packCoreChains(search.chains)),record.sha256);
}
console.log(JSON.stringify({core,...out,certificate_sha256:record.sha256}));

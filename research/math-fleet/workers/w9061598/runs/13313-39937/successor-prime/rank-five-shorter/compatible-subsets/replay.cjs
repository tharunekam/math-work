"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const root=path.resolve(__dirname,"../.."),read=f=>JSON.parse(fs.readFileSync(path.join(root,f),"utf8"));
const plan=read("rank-five-shorter/compatible-subsets/plan.json"),{subsetCheck}=require("./subset-obstructions.cjs");
const N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
function inverse(a){let r=N,v=(a%N+N)%N,s=0n,t=1n;while(v){const q=r/v;[r,v]=[v,r-q*v];[s,t]=[t,s-q*t];}assert.equal(r,1n);return (s%N+N)%N;}
const folder=(p,rx)=>fs.readdirSync(path.join(root,p)).filter(x=>rx.test(x)).sort().flatMap(x=>{const a=read(p+"/"+x);return Array.isArray(a)?a:a.rows||[a]});
const a=read("rank-five-18-spare/trace-plan.json"),b=read("rank-five-shorter/late-18/trace-plan.json");
const base589=read("rank-six-shorter/short-geometry.json"),base524=read("rank-six-34-directed/extended-geometry.json"),base387=read("rank-six-spare35-geometry.json");
const candidates={
 "five-462":{pool:a.pool,rows:folder("rank-five-18-spare/traces",/^(fresh|composed)-[0-9]+\.json$/)},
 "late-1011":{pool:b.pool,rows:folder("rank-five-shorter/late-18/traces",/^(fresh|lift)-[0-9]+\.json$/)},
 "six-589":{pool:base589.pool,rows:[...read("rank-six-shorter/extended-pool.json").composed,...folder("rank-six-shorter/traces",/^fresh-[0-9]+\.json$/),...folder("rank-six-shorter/compositions",/^by-prime-[0-9]+\.json$/)]},
 "six-524":{pool:base524.pool,rows:[...read("rank-six-34-directed/extended-pool.json").composed,...folder("rank-six-34-directed/traces",/^fresh-[0-9]+\.json$/)]},
 "six-387":{pool:base387.pool,rows:[...read("rank-six-spare35-traces/composed.json").rows,...folder("rank-six-spare35-traces",/^fresh-[0-9]+\.json$/)]}
};
const lib=fs.readFileSync(path.join(root,"rank-five-18-spare/trace.cjs"),"utf8");
const impl=Function(lib.slice(lib.indexOf("function gcd"),lib.indexOf("function context"))+";return {exponent,run}")();
const sources=plan.sourcePools.map(k=>{
 const data=candidates[k.name],rows=new Map(data.rows.map(z=>[String(z.prime),z]));
 assert.equal(data.pool.length,k.poolCount);assert.equal(new Set(data.pool).size,k.poolCount);
 const E=impl.exponent(N,data.pool,true);
 for(const d of k.availableCharacters){
  const z=rows.get(d),q=BigInt(d);assert.ok(z,"missing prior character "+k.name+"/"+d);assert.equal(q%4n,3n);
  const t=2n*(4n+q)*inverse(4n-q)%N;
  assert.equal(z.trace,String(t));assert.equal(z.gcd,"1");assert.equal(gcd(N,BigInt(z.residue)-2n),1n);
  if(process.argv.includes("--full-characters"))assert.equal(impl.run(N,d,E,null,"fresh").residue,z.residue);
 }
 return {name:k.name,pool:data.pool,d:k.availableCharacters};
});
const {collectRows}=require("../directed.cjs"),{first,after}=require("../extend.cjs"),original=collectRows(),terminal=[];
for(const n of [14,15,16,17]){
 let inp=first(original,n);
 for(let level=2;level<=18-n;level++){const rec=[];for(let i=0;i<inp.length;i+=64){const v=read("rank-five-shorter/level-"+level+"-"+n+"/range-"+String(i).padStart(4,"0")+".json");assert.equal(v.total,inp.length);assert.equal(v.start,i);rec.push(...v.records);}inp=after(rec);}
 terminal.push(...inp.map(z=>z.row));
}
const common=read("rank-five-shorter/late-18/geometry.json"),group=common.geometry.group;
assert.equal(original[18].length,6489);assert.equal(terminal.length,3237);
let groupTest=new Set([1]);
for(const b of [13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n]){
 const f=Number(b%6656n);
 for(const a of [...groupTest]){let v=a;do{groupTest.add(v);v=v*f%6656;}while(v!==a);}
}
assert.deepEqual([...groupTest].sort((a,b)=>a-b),[...group].sort((a,b)=>a-b));
const priorRoots=plan.previouslyExcludedTipProducts;
for(const t of priorRoots){
 const f=fs.existsSync(path.join(root,"rank-five-18-spare/root-"+t+".json"))?"rank-five-18-spare/root-"+t+".json":"rank-five-shorter/late-18/root-"+t+".json";
 const prior=read(f);assert.equal(prior.tip,t);assert.deepEqual(prior.hits,[]);
}
const regular=subsetCheck(original[18],sources,priorRoots,group),late=subsetCheck(terminal,sources,priorRoots,group);
for(const [actual,expected]of [[regular,plan.regular],[late,plan.late]]){
 assert.deepEqual(actual.counter,expected.counts);assert.equal(actual.clear.length,expected.fullyExcludedByPriorResults);assert.deepEqual(actual.products,expected.remainingProducts);
}
const order=(a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(a)>BigInt(b)?1:0;
const firstSet=regular.products.map(z=>z.product).sort(order),rest=late.products.map(z=>z.product).filter(t=>!firstSet.includes(t)).sort(order);
assert.deepEqual([...firstSet,...rest],plan.orderedRemainingProducts);
const {rootFilter,exactFloorRoot,checkRootProduct}=require("../../rank-five-18-spare/rank-five-roots.cjs");
const filter=process.argv.includes("--full-roots")?rootFilter(N,63):null;
let start=0,totals={Hcount:0,direct:0,possibleRoots:0,masked:0,exact:0,congruent:0};
const rowsByProduct=new Map();
for(const file of fs.readdirSync(path.join(__dirname,"roots")).filter(f=>/^range-\d+\.json$/.test(f)).sort()){
 const range=read("rank-five-shorter/compatible-subsets/roots/"+file);assert.equal(range.start,start);assert.equal(range.end,start+range.rows.length);
 for(const z of range.rows){
  assert.equal(z.tip,plan.orderedRemainingProducts[start++]);assert.deepEqual(z.hits,[]);assert.equal(z.possibleRoots,z.masked+z.exact);
  if(filter)assert.deepEqual(checkRootProduct(z.tip,N,filter,exactFloorRoot),z);
  rowsByProduct.set(z.tip,z);for(const k of Object.keys(totals))totals[k]+=z[k];
 }
}
if(process.argv.includes("--complete"))assert.equal(start,plan.orderedRemainingProducts.length);
console.log(JSON.stringify({coveredRootProducts:start,required:plan.orderedRemainingProducts.length,regularComplete:regular.products.every(x=>rowsByProduct.has(x.product)),lateComplete:late.products.every(x=>rowsByProduct.has(x.product)),totals},null,2));

const profiles=require("../symbolic/words.cjs").reconstruct();
const certified=[...priorRoots,...rowsByProduct.keys()];
const summary=read("rank-five-shorter/compatible-subsets/coverage.json");
for(const [length,expected] of [[17,summary.symbolic18],[16,summary.symbolic17]]){
 const rr=profiles.filter(x=>x.names.length===length).map(x=>x.names);
 const v=subsetCheck(rr,sources,certified,group);assert.deepEqual(v.counter,expected);assert.equal(v.products.length,0);assert.equal(v.clear.length,rr.length);
}
assert.deepEqual(totals,summary.finalTotals);

module.exports={sources,group,certified};

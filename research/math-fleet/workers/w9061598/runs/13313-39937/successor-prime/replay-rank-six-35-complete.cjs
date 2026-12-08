"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
function summarize35(G,sp,nm,composed,raw,oldRoot,lateRoot){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},check=(x,why)=>{if(!x)throw Error(why)};
 check(JSON.stringify(composed.pool)===JSON.stringify(G.pool),"trace pool mismatch");const oldMap=new Map([...oldRoot,...lateRoot].map(row=>[row.tip,row])),roots=new Map(),traces=new Map(composed.rows.map(q=>[String(q.prime),q]));
 const totals={Hcount:0,direct:0,possibleRoots:0,masked:0,exact:0,congruent:0},old={Hcount:0,direct:0,roots:0,congruentRoots:0};
 for(const [i,t]of G.newProducts.entries()){
  const q=raw["product-"+String(i).padStart(3,"0")+".json"];check(q&&q.tip===t&&q.hits.length===0,"root membership "+t);check(q.masked+q.exact===q.possibleRoots&&q.congruent<=q.exact&&q.direct<=q.Hcount,"root counters");
  for(const k of Object.keys(totals)){check(Number.isSafeInteger(q[k])&&q[k]>=0,"root counter "+k);totals[k]+=q[k]}roots.set(t,q);
 }
 for(const t of G.products)if(!roots.has(t)){const z=oldMap.get(t);check(z&&z.hits.length===0,"absent prior root product "+t);for(const k of Object.keys(old)){check(Number.isSafeInteger(z[k])&&z[k]>=0,"prior root counter");old[k]+=z[k]}roots.set(t,z)}
 for(const p of G.newDiscriminants){const z=raw["fresh-"+p+".json"];check(z&&String(z.prime)===String(p)&&z.exponentBits===224423&&!traces.has(String(p)),"fresh trace "+p);traces.set(String(p),z)}
 for(const p of G.discriminants){const z=traces.get(String(p));check(z&&z.gcd==="1"&&gcd(C,BigInt(z.residue)-2n)===1n,"missing discriminant or nonunit "+p)}
 check(roots.size===226&&new Set(G.discriminants.map(String)).size===109&&sp.rows===G.rowCount&&sp.collisions.length===0&&sp.maximumCapWithResidualSpare<3329&&nm.valuationCap<3329,"terminal contradiction");
 return {scope:"Exceptional six repeated odd primes 10321,13313,39937,F,P,r at hypothetical total support 63",poolSize:G.pool.length,traces:{required:G.discriminants.length,composedRequired:G.previouslyCoveredDiscriminants,directNew:G.newDiscriminants.length,exponentBits:224423,allGcdOne:true},rootProducts:{required:G.products.length,previous:G.previouslyCoveredRootProducts,fresh:G.newProducts.length,newCounters:totals,previousCounters:old,divisorsFound:0},exclusions:{rows35:G.rowCount,dyadicCap35:sp.maximumCapWithResidualSpare,tipSubsets35:sp.subsets,rows36:nm.completed,dyadicCap36:nm.valuationCap,requiredDyadicValuation:3329},remainingPrefixes:{32:nm.boundaries[32],33:nm.boundaries[33],34:nm.boundaries[34],total:nm.boundaries[32]+nm.boundaries[33]+nm.boundaries[34]}};
}
const G=read("rank-six-spare35-geometry.json"),sp=read("rank-six-spare35.json"),nm=read("rank-six-named36.json");
const composed=read("rank-six-spare35-traces/composed.json"),old=read("rank-six-33-tip-obstructions.json").rootChecks,late=read("rank-six-late-candidates.json").supplementaryRootCases;
const raw={};for(const dir of ["rank-six-spare35-roots","rank-six-spare35-traces"])for(const f of fs.readdirSync(path.join(__dirname,dir)).filter(f=>/^(fresh-|product-)\d+\.json$/.test(f)))raw[f]=read(dir+"/"+f);
const actual=summarize35(G,sp,nm,composed,raw,old,late);assert.deepEqual(actual,read("rank-six-35-complete.json"));
if(process.argv.includes("--full-traces")){
 const text=fs.readFileSync(path.join(__dirname,"replay-rank-six-33-tip-obstructions.cjs"),"utf8");
 const {cTipProfile,tracePair,quadraticTrace}=Function(text.slice(text.indexOf("function quadraticTrace"),text.indexOf("function exactFloorRoot"))+"\nreturn {cTipProfile,tracePair,quadraticTrace}")();
 const previous=new Map(composed.rows.map(z=>[String(z.prime),z]));
 for(const q of G.discriminants){
  const a=cTipProfile([q],G.pool,tracePair),b=cTipProfile([q],G.pool,quadraticTrace);
  assert.deepEqual(a,b);const expected=raw["fresh-"+q+".json"]||previous.get(String(q));
  assert.equal(a.exponentBits,actual.traces.exponentBits);for(const k of ["trace","residue","gcd"])assert.equal(a.rows[0][k],expected[k]);
 }
}
if(process.argv.includes("--full-roots")){
 const {rootFilter,exactFloorRoot,checkRootProduct}=require("./rank-six-spare35-roots/filter.cjs");
 const n=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),filter=rootFilter(n);
 for(const t of G.products){const out=checkRootProduct(t,n,filter,exactFloorRoot);assert.deepEqual(out.hits,[]);
  const i=G.newProducts.indexOf(t);if(i>=0)assert.deepEqual(out,raw["product-"+String(i).padStart(3,"0")+".json"]);
 }
}
console.log(JSON.stringify(actual,null,2));

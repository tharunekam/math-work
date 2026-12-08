"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=(from,file)=>JSON.parse(fs.readFileSync(path.join(from,file),"utf8"));
const dirFiles=(from,rx)=>fs.readdirSync(from).filter(f=>rx.test(f)).sort().map(f=>read(from,f));
function collectNamed35(options){
 const {geometry:g,data,traces,priorRoots,newRoots}=options,N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const verify=(ok,why)=>{if(!ok)throw Error(why);},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;};
 verify(g.wordCollisions.length===0&&g.maxCap<3329,"word or cap discrepancy");
 verify(data.poolSize===g.pool.length&&data.gcdC==="1"&&data.fixed.every(z=>z.terminalGcd==="1"&&z.poolGcd==="1"),"invalid fixed cofactor");
 verify(JSON.stringify(data.variable.map(z=>z.terminalGcd))===JSON.stringify(["15","105","15"]),"variable layer gcd");
 for(const z of data.variable)for(const row of z.small)verify(row.larger||row.cofactorBits>1,"insufficient variable cofactor");
 const merged=new Map(traces.map(z=>[String(z.prime),z])),priors=new Map(priorRoots.map(z=>[String(z.tip),z])),fresh=new Map(newRoots.map(z=>[String(z.tip),z]));
 const counts={newProducts:0,newH:0,newDirect:0,newRootCandidates:0,newMasked:0,newExact:0,newCongruent:0,inheritedProducts:0};
 for(const q of g.discriminants){const z=merged.get(q);verify(z&&z.gcd==="1"&&gcd(N,BigInt(z.residue)-2n)===1n,"missing or nonunit trace "+q);}
 for(const t of g.products){const z=fresh.get(t)??priors.get(t);verify(z&&z.hits.length===0,"missing root or unexpected divisor "+t);
  if(fresh.has(t)){verify(z.masked+z.exact===z.possibleRoots&&z.congruent<=z.exact,"inconsistent root tally");counts.newProducts++;counts.newH+=z.Hcount;counts.newDirect+=z.direct;counts.newRootCandidates+=z.possibleRoots;counts.newMasked+=z.masked;counts.newExact+=z.exact;counts.newCongruent+=z.congruent;}else counts.inheritedProducts++;
 }
 return {pool:g.pool.length,discriminants:g.discriminants.length,rootProducts:g.products.length,allRequiredTraceGcdsAreOne:true,divisors:[],counts,excludedNamed35:g.rows,dyadicCap:g.maxCap,requiredValuation:3329,subsets:g.subsets};
}
module.exports={collectNamed35};
if(require.main===module){
 const here=__dirname,up=path.join(here,".."),g=read(here,"extended-geometry.json"),data=read(here,"extended-pool.json"),priorDir=path.join(up,"rank-six-spare35-roots");
 const inherited=[...read(up,"rank-six-33-tip-obstructions.json").rootChecks,...read(up,"rank-six-late-candidates.json").supplementaryRootCases,...dirFiles(priorDir,/^product-\d+\.json$/)];
 const fresh=dirFiles(path.join(here,"roots"),/^root-\d+\.json$/),traces=[...data.composed,...dirFiles(path.join(here,"traces"),/^fresh-\d+\.json$/)];
 const raw=collectNamed35({geometry:g,data,traces,priorRoots:inherited,newRoots:fresh});assert.deepEqual(raw,read(here,"named-complete.json"));
 if(process.argv.includes("--full")){
  const {checkRootProduct,rootFilter,exactFloorRoot}=require("../rank-six-spare35-roots/filter.cjs"),N=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),filter=rootFilter(N);
  for(const t of g.products){const row=checkRootProduct(t,N,filter,exactFloorRoot);const stored=fresh.find(x=>x.tip===t);if(stored)assert.deepEqual(row,stored);assert.deepEqual(row.hits,[]);}
  const source=fs.readFileSync(path.join(up,"replay-rank-six-33-tip-obstructions.cjs"),"utf8"),api=Function(source.slice(source.indexOf("function quadraticTrace"),source.indexOf("function exactFloorRoot"))+"\nreturn {tracePair,quadraticTrace,cTipProfile}")();
  for(const q of g.discriminants){const a=api.cTipProfile([q],g.pool,api.tracePair),b=api.cTipProfile([q],g.pool,api.quadraticTrace);assert.deepEqual(a,b);const want=traces.find(z=>String(z.prime)===q);for(const k of ["trace","residue","gcd"])assert.equal(want[k],a.rows[0][k]);}
 }
 console.log(raw);
}

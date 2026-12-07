'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const {createRequire}=require('node:module');
const {independentGraph}=require('./independent-graph');
const tree=path.join(__dirname,'original');
const originalRequire=createRequire(path.join(tree,'run.js'));
const scope=originalRequire('./scope.json');
const expected=originalRequire('./ledger.json');
const natural=originalRequire('./core/high/initial/spectral.json');
function varianceCeiling(natural,graph){const c=natural.scale.map(BigInt),N=BigInt(c.length),L=40n,Q=10n**12n,R=10n**12n,ceil=(a,b)=>(a+b-1n)/b,s=c.map((_,d)=>{let a=0n;for(let i=0;i+d<c.length;i++)a+=(c[i]*c[i+d])**2n;return a;});const v=graph.maximize(48,40,[(d,j)=>ceil(2n*s[d]*BigInt((j-d)**2)*(Q+20n)**2n*R,N*N*L*Q**6n)]).best[0];return {trillionths:v.toString(),millionths:Number(ceil(v,1000000n))};}
function verifyIntervals(){
 assert.equal(scope.n,48);assert.equal(scope.L,40);assert.equal(scope.claimedWhole,true);
 const upper=1193386972819n;let cursor=0,least=Infinity,rawBranches=0,rows=0;
 for(const group of expected)for(const cell of group.cells){
  const [lo,hi,v,,ok,info]=cell;
  assert.equal(lo,cursor);assert(hi>lo&&ok);assert(BigInt(v)*100000n>upper);cursor=hi;least=Math.min(least,v);rows++;
  if(info){const b=info.branches;assert(b.length);for(let j=0;j<b.length;j++){
    assert(Number.isSafeInteger(b[j].from)&&b[j].from>=0);
    if(j)assert.equal(b[j].from,b[j-1].cap);
    if(j+1===b.length)assert.equal(b[j].cap,null);else assert(b[j].cap>b[j].from);
   }assert.equal(v,Math.max(info.base,Math.min(...b.map(x=>x.score))));rawBranches+=b.length;}
 }
 assert.equal(cursor,682089);assert.equal(rows,16);assert.equal(rawBranches,67);assert.equal(least,11934640);
 return {cursor,rows,rawBranches,least,marginTrillionths:String(BigInt(least)*100000n-upper)};
}
const independent=independentGraph(48,40);
assert.equal(independent.count,14278356656620n);
const envelope=originalRequire('./scale').verifyScale(natural);
const endpoint=varianceCeiling(natural,independent);
assert.equal(endpoint.trillionths,'672047110715');assert(endpoint.millionths<=682089);
const script=fs.readFileSync(path.join(tree,'run.js'),'utf8');
const needle="graph=mod(JSON.parse(base.A.low['source-and-inputs.json']).sources['exact-energy-path.js'])";
assert.equal(script.split(needle).length,2);
const program=script.replace(needle,'graph=independent');
new Function('require','__dirname','process','console','independent',program)(originalRequire,tree,process,console,independent);
console.log(JSON.stringify({words:String(independent.count),physicalTables:originalRequire('./row-tables.json').length,trialRays:Object.fromEntries(Object.entries(originalRequire('./trial-prices.json')).map(([name,d])=>[name,d.rays.length])),envelope,endpoint,summary:verifyIntervals(),fullInputs:process.argv.includes('--full-inputs')}));

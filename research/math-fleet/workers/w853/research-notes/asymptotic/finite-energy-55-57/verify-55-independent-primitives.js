"use strict";
const assert=require("node:assert/strict"),path=require("node:path"),ar=path.resolve(__dirname,"../../../arithmetic");
const {distancePermanent}=require("./distance-permanent-independent"),{tangent}=require("./column-tangent-independent"),{makeTangent}=require(path.join(ar,"column-block-capacity/tangent")),{groups}=require(path.join(ar,"column-block-capacity/transposition-panels")),native=require(path.join(ar,"natural-normalized-21-169.json")).rows;
function factorialReference(n){const v=Array.from({length:n},(_,i)=>i);let sum=0n;function walk(i,p){if(i===n){sum+=p;return;}for(let j=i;j<n;j++){[v[i],v[j]]=[v[j],v[i]];if(v[i]!==i)walk(i+1,p*BigInt(Math.abs(v[i]-i)));[v[i],v[j]]=[v[j],v[i]];}}walk(0,1n);return sum;}
for(let n=1;n<=9;n++)assert.equal(distancePermanent(n),factorialReference(n));const perms={};for(const n of [55,56,57]){const p=distancePermanent(n);assert.equal(String(p),native.find(v=>v.order===n).permanent);perms[n]=String(p);}
const n=55,id=Array.from({length:n},(_,i)=>i);let tested=0;
for(const sparse of [[],[[1,5],[2,4],[4,6],[5,2],[6,7],[7,1]],[[1,3],[2,4],[3,5],[4,6],[5,2],[6,7],[7,8],[8,1]]]){
 const f=id.slice();for(const [i,j]of sparse)f[i]=j;const p=tangent(f,perms[55]),q=makeTangent(f,groups(55),perms[55]);assert(p&&q&&p.scale===q.scale);
 for(let k=0;k<9;k++){const b=id.slice();if(k){const i=1+k,j=n-1-k;[b[i],b[j]]=[b[j],b[i]];}let x=p.base;for(let d=1;d<n;d++)x+=p.slope[d]*(p.logs[b[d]]-p.logs[d]);assert.equal(x,q.lower(b));tested++;}
}
console.log(JSON.stringify({bruteForceOrders:[1,2,3,4,5,6,7,8,9],naturalPermanents:perms,exactTangentComparisons:tested},null,2));

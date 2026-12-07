"use strict";
const assert=require("node:assert/strict"),{pathPermanent}=require("./small-path"),expected=require("./values.json");
function brute(n,B,row,col){const R=Array.from({length:n},(_,i)=>i).filter(i=>i!==row);let total=0n;
 function rec(i,used,v){if(i===R.length){total+=v;return;}for(let j=0;j<n;j++)if(j!==col&&j!==R[i]&&!(used&(1<<j))){const d=Math.abs(R[i]-j);rec(i+1,used|(1<<j),v*BigInt(d<B.length?B[d]:d));}}rec(0,0,1n);return String(total);}
let controls=0;for(let n=4;n<=9;n++)for(const B of [[0],[0,2,1],[0,1,2,4,3],[0,2,1,4,3],[0,1,4,2,3],[0,3,1,2]]){assert.equal(pathPermanent(n,B).value,brute(n,B,-1,-1));controls++;}
for(const B of [[0],[0,2,1],[0,2,1,4,3]])for(let n=4;n<=7;n++)for(let i=0;i<n;i++)for(let j=0;j<n;j++){assert.equal(pathPermanent(n,B,i,j).value,brute(n,B,i,j));controls++;}
for(const r of expected.bases)assert.equal(pathPermanent(32,r.inner).value,r.permanent);
let before=0n;const B=[0,2,1,4,3],P=BigInt(expected.bases.find(r=>r.inner.join(",")===B.join(",")).permanent);
assert(P>BigInt(expected.natural));for(const row of expected.tail){const d=row.d;let mixed=0n;for(const z of row.minors){
  assert.equal(z.j-z.i,d);const v=pathPermanent(32,B,z.i,z.j).value;assert.equal(v,z.M);mixed+=BigInt(2*z.i===31-d?1:2)*BigInt(v);}
 assert.equal(row.minors.length,Math.ceil((32-d)/2));row.minors.forEach((r,i)=>assert.equal(r.i,i));const W=2n*BigInt(d)*mixed;assert.equal(String(W),row.W);assert(W>before);before=W;}
assert.deepEqual(expected.tail.map(r=>r.d),[31,30,29,28,27,26]);
console.log(JSON.stringify({n:32,controls,strictTailPermutations:720,fromLag:26,basePermanent:String(P)}));
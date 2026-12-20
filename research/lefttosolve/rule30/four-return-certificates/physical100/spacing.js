'use strict';
const assert=require('node:assert/strict'),r=require('./result-full.json');
const P=r.period,S=r.survive;
const sums=new Map();
for(let i=0;i<S.length;i++)for(let j=i;j<S.length;j++){
 const u=(S[i]+S[j])%P;
 assert(!sums.has(u));sums.set(u,[S[i],S[j]]);
}
const spans=Array.from({length:S.length-1},(_,k)=>Math.min(...S.map((a,i)=>{
 const j=i+k+1;
 return 2*(S[j%S.length]+(j>=S.length?P:0)-a);
})));
assert.deepEqual(spans,[8,405853437960,584115552264,989968990216,1889785610248,3023656976392]);
console.log(JSON.stringify({unique_pair_sums:sums.size,minimum_spans:spans}));

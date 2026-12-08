'use strict';
const assert=require('node:assert/strict');
function weight(q,h,v){return v===h?1n:(q-1n)*q**BigInt(h-v-1);}
function count(n,k,q,h,minimum=1){
 let states=new Map([['',1n]]);
 for(let i=0;i<n;i++){
  const nxt=new Map();
  for(const [key,ways]of states){let prev=key?key.split(',').map(Number):[];
   for(let v=minimum;v<=h;v++){
    let next=prev.concat(v).sort((a,b)=>a-b).slice(0,k).join(',');
    nxt.set(next,(nxt.get(next)||0n)+ways*weight(q,h,v));
   }
  }
  states=nxt;
 }
 let total=0n;for(const [key,w]of states)if(key.split(',').map(Number).reduce((a,b)=>a+b,0)>=h)total+=w;
 return total;
}
function brute(n,k,q,h){
 const m=Number(q)**h, choices=[];
 for(let x=0;x<m;x+=Number(q)){let v=0,y=x;while(v<h&&y%Number(q)===0){v++;y/=Number(q);}choices.push(v);}
 let total=0n;
 function step(vs){if(vs.length===n){const s=vs.slice().sort((a,b)=>a-b).slice(0,k).reduce((a,b)=>a+b,0);if(s>=h)total++;return;}for(let v of choices)step(vs.concat(v));}
 step([]);return total;
}
let controls=0;
for(const q of [2n,3n])for(let h=1;h<=4;h++)for(let n=2;n<=4;n++)for(let k=2;k<=Math.min(3,n);k++){
 assert.equal(count(n,k,q,h),brute(n,k,q,h)); controls++;
}
const results=[];
for(const q of [13n,19n])for(const h of [1,2,3,4,5,6,9,12]){
 const a=count(17,3,q,h),b=count(16,2,q,h),ceil=(n,d)=>Math.floor((n+d-1)/d);
 assert.ok(q**BigInt(17*(h-ceil(h,3)))<=a&&a<=BigInt(h+1)**17n*q**BigInt(17*h-ceil(17*h,3)));
 assert.ok(q**BigInt(16*(h-ceil(h,2)))<=b&&b<=BigInt(h+1)**16n*q**BigInt(16*h-ceil(16*h,2)));
 const one=q**BigInt(h-1)*b,two=q**BigInt(2*(h-1));
 const total=2n*a+34n*(q-1n)*one+272n*(q-1n)**2n*two;
 assert.equal(total,2n*count(17,3,q,h,0));
 results.push({q:String(q),h,constantResidue:String(a),oneExceptionResidue:String(one),
    twoExceptionResidue:String(two),allRankAtMostEleven:String(total)});
}
console.log(JSON.stringify({smallIndependentControls:controls,results},null,2));

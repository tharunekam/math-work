'use strict';
const {circleField,octagonScale}=require('./verify_seven_low_hosts.js');
function nonagonFreeAxes(R){
 const {root,scale,multiply}=R,add=(a,b)=>a.map((v,j)=>v+b[j]),sub=(a,b)=>a.map((v,j)=>v-b[j]),tr=i=>add(root(i),root(-i)),eq=(u,v)=>u.every((x,i)=>x===v[i]);
 function test(A,B){const out=[];function perm(t,rem){if(!rem.length){let h=sub(A[1],A[0]),k=sub(B[t[1]],B[t[0]]);if(t.every((v,i)=>eq(multiply(sub(A[i],A[0]),k),multiply(sub(B[v],B[t[0]]),h))))out.push(t);return;}for(const r of rem)perm([...t,r],rem.filter(z=>z!==r));}perm([],[0,1,2,3]);return out;}
 const base=[1,2,3,4].map(tr),out=[];for(let i=1;i<=4;i++){let other=[0,1,2,3,4].filter(k=>k!==i).map(tr);out.push({omitted:i,matches:test(base,other)});}return out;
}
const grades={};
for(let a=0;a<8;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
 const steps=[...new Set([a-b,a-c,b-c].map(k=>Math.min(k,8-k)))].sort();
 if(!(steps in grades))grades[steps]=octagonScale(circleField(16),steps);
}
const nonagon=nonagonFreeAxes(circleField(9));
if(Object.values(grades).some(a=>a.length)||Object.keys(grades).length!==5||nonagon.some(v=>v.matches.length))throw Error('surviving exceptional free shell');
console.log(JSON.stringify({octagon:grades,nonagon}));

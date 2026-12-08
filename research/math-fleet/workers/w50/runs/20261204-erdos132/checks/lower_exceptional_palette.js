"use strict";
// F9 elements a+bi encoded a+3b, i^2=-1.
const sub=(a,b)=>((a%3+3-b%3)%3)+3*((Math.floor(a/3)+3-Math.floor(b/3))%3);
const mul=(a,b)=>((a%3*(b%3)+9-Math.floor(a/3)*Math.floor(b/3))%3)+3*((a%3*Math.floor(b/3)+Math.floor(a/3)*(b%3))%3);
const P=Array.from({length:81},(_,n)=>[Math.floor(n/9),n%9]);
const N=(p,q)=>mul(sub(p[0],q[0]),sub(p[1],q[1]));
const A=P[0],B=P[10],eq=(p,q)=>p[0]===q[0]&&p[1]===q[1];
const good=(p,q)=>[0,1,3].includes(N(p,q));
const C=P.filter(p=>!eq(p,A)&&!eq(p,B)&&good(p,A)&&good(p,B));
const expected=[[0,1],[0,7],[1,0],[1,3],[2,2],[3,1],[7,0]];
if(JSON.stringify(C)!==JSON.stringify(expected))throw Error("anchor list");
let compatiblePairs=[],supportMasks=0,validSupports=0,best=0,weightChecks=0;
for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++)if(good(C[i],C[j])){
  if(N(C[i],C[j])!==0||![N(A,C[i]),N(A,C[j])].includes(0)||![N(B,C[i]),N(B,C[j])].includes(0))throw Error("pair zero neighbor");
  compatiblePairs.push([i,j]);
}
for(let mask=0;mask<1<<C.length;mask++){
  supportMasks++;
  const S=[A,B,...C.filter((p,i)=>mask>>i&1)];
  if(!S.every(p=>S.every(q=>good(p,q))))continue;
  validSupports++;
  const w=S.map(p=>S.some(q=>!eq(p,q)&&N(p,q)===0)?1:3);
  const count=w.reduce((a,b)=>a+b,0);best=Math.max(best,count);
  if(count>9)throw Error("support bound");
}
for(let k=1;k<=9;k++)for(let mask=0;mask<3**k;mask++){
  const w=[];let m=mask;for(let i=0;i<k;i++){w.push(1+m%3);m=Math.floor(m/3)}
  if(w.reduce((a,b)=>a+b*(b-1),0)>2*w.reduce((a,b)=>a+b,0))throw Error("rare budget");
  const t=w.filter(x=>x===3).length;
  const diamOK=t===0||(t===1&&w.every(x=>x!==2));
  if(diamOK&&k<=5&&w.reduce((a,b)=>a+b,0)>10)throw Error("diameter bound");
  weightChecks++;
}
console.log(JSON.stringify({anchorPoints:81,compatiblePairs,supportMasks,validSupports,maxWeightedSupport:best,weightChecks,failures:0},null,2));

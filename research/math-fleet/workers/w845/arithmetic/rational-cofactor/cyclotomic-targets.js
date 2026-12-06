"use strict";
function mul(a,b){const c=Array(a.length+b.length-1).fill(0);a.forEach((u,i)=>b.forEach((v,j)=>{c[i+j]+=u*v}));return c;}
function div(a,b){if(b[0]!==1)throw Error("not normalized");const p=a.slice(),q=[];for(let i=0;i<=a.length-b.length;i++){const v=p[i];q[i]=v;for(let j=0;j<b.length;j++)p[j+i]-=v*b[j];}return p.every(x=>x===0)?q:null;}
const phi=[[1],[1,-1]];
function cyclo(n){
 if(phi[n])return phi[n];
 let a=[1,...Array(n-1).fill(0),-1];
 for(let i=1;i<n;i++)if(n%i===0)a=div(a,cyclo(i));
 if(!a)throw Error("cyclotomic mismatch");return phi[n]=a;
}
function candidates(){let data=[];
 for(let mask=0;mask<32;mask++){
  let factors=[mask&1?2:1,8,32,...(mask&2?[3,6,12]:[24]),mask&4?10:5,mask&8?14:7,mask&16?18:9];
  let D=factors.reduce((a,n)=>mul(a,cyclo(n)),[1]);
  if(D.length!==46)throw Error("wrong degree");
  const vals=Array(10080).fill(0);vals[0]=1;let max=1,firstBad=null;
  for(let n=1;n<vals.length;n++){for(let j=1;j<D.length&&j<=n;j++)vals[n]-=D[j]*vals[n-j];const x=Math.abs(vals[n]);if(x>max)max=x;if(x>1&&firstBad===null)firstBad=n;}
  let numerator=[1,...Array(10079).fill(0),-1],q=div(numerator,D);if(!q||q.some((x,i)=>x!==vals[i])||vals.slice(q.length).some(x=>x!==0))throw Error("period verification");
  data.push({mask,factors,D,firstBad,max,first:vals.slice(0,20),period:10080});
 }
 return data;
}
module.exports={candidates,cyclo,div,mul};
"use strict";
function scaled(input) {
 const n=input.length, u=Array(n).fill(1/n);
 let s;
 for(let t=0;t<1200;t++){
  s=u.map((_,i)=>u.reduce((v,w,j)=>v+input[Math.abs(i-j)]*w,0));
  if(Math.max(...s.map((v,i)=>Math.abs(v*u[i]-1)))<8e-15)break;
  if(t===1199)throw Error("scaling convergence");
  s.forEach((v,i)=>u[i]=Math.sqrt(u[i]/v));
 }
 return {u,S:u.map((a,i)=>u.map((b,j)=>a*input[Math.abs(i-j)]*b))};
}
function inverseAndLogDet(a){
 const n=a.length, A=a.map(r=>r.slice()), inv=A.map((_,i)=>A.map((__,j)=>Number(i===j)));
 let logdet=0;
 for(let i=0;i<n;i++){
  const pivot=A[i][i];if(!(pivot>0))throw Error("nonpositive pivot");
  logdet+=Math.log(pivot);
  for(let k=0;k<n;k++){A[i][k]/=pivot;inv[i][k]/=pivot;}
  for(let j=0;j<n;j++){if(j===i)continue;const b=A[j][i];for(let k=0;k<n;k++){A[j][k]-=b*A[i][k];inv[j][k]-=b*inv[i][k];}}
 }
 return {inv,logdet};
}
function kernel(input,gradient){
 const n=input.length,{u,S}=scaled(input),test=sign=>S.map((row,i)=>row.map((v,j)=>Number(i===j)+sign*(1/n-v)));
 const a=inverseAndLogDet(test(-1)),b=inverseAndLogDet(test(1)),value=-(a.logdet+b.logdet)/2;
 if(!gradient)return value;
 const R=a.inv.map((row,i)=>row.map((v,j)=>(v-b.inv[i][j])/2)),rhs=R.map((row,i)=>2*row.reduce((s,v,j)=>s+v*S[i][j],0));
 const resp=inverseAndLogDet(S.map((row,i)=>row.map((v,j)=>v+Number(i===j)))).inv.map(row=>row.reduce((s,v,j)=>s+v*rhs[j],0));
 const bands=u.map((_,d)=>{let z=0;for(let i=0;i<n-d;i++)z+=u[i]*u[i+d]*(resp[i]+resp[i+d]-2*R[i][i+d]);return z;});
 return {bands,value};
}
function run(n){
 const identity=Array.from({length:n},(_,i)=>i),base=kernel(identity,true),diff=[];
 for(let d=1;d<n-1;d++)diff.push(base.bands[d]-base.bands[d+1]);
 const d=1+diff.map(Math.abs).indexOf(Math.max(...diff.map(Math.abs))),e=.002,scaledStep=t=>identity.map((v,i)=>v+(i===d?t:i===d+1?-t:0));
 const finite=(kernel(scaledStep(e),false)-kernel(scaledStep(-e),false))/(2*e),value=diff[d-1];
 if(Math.abs(finite-value)>1e-10)throw Error("linear response check");
 return {n,largest_adjacent_derivative_at:d,scaled_maximum:n**3*Math.abs(value),signed_derivative:value,central_difference:finite,absolute_error:Math.abs(finite-value)};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify([21,32,48,64,96,128].map(run),null,2));

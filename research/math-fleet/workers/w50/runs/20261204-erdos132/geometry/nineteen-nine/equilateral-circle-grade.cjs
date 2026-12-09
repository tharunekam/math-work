'use strict';
const {anchor,project}=require('./moving-spectrum-slices.cjs');
function grade(word){
 const w=Array.from(word,Number),q=1+Math.max(...w),state=anchor(w,q),A=state.A,n=A.length;
 const positions=Array.from({length:q},()=>Array.from({length:q},()=>Array(q)));let size=0;
 for(let a=0;a<q;a++)for(let b=a;b<q;b++)for(let c=b;c<q;c++){
  for(const [i,j,k]of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])positions[i][j][k]=size;
  size++;
 }
 const length=label=>Array.from({length:q},(_,i)=>i<=label?1:0),trials=[];
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
  const side=A[a][b];if(side!==A[a][c]||side!==A[b][c])continue;
  const L=length(side),sites=[];
  for(let v=0;v<n;v++){
   const labels=[length(A[v][a]),length(A[v][b]),length(A[v][c])],linear=L.map((x,i)=>labels.reduce((s,r)=>s+r[i],0)-2*x),row=Array(size).fill(0);
   for(let i=0;i<q;i++)if(L[i])for(let j=0;j<q;j++)if(L[j])for(let k=0;k<q;k++)if(linear[k])row[positions[i][j][k]]+=L[i]*L[j]*linear[k];
   if(!project(row,state.cell.basis,state.cell.Ufree).some(x=>x!==0n))sites.push(v);
  }
  const trial={triangle:[a,b,c],side,sites};trials.push(trial);
  if(sites.length>=7)return {word,base:[state.cell.source,state.cell.target],empty:'seven concyclic sites forced by an equilateral triangle',...trial,trials};
 }
 return {word,base:[state.cell.source,state.cell.target],maximumForcedCircle:Math.max(0,...trials.map(t=>t.sites.length)),trials};
}
module.exports={grade};

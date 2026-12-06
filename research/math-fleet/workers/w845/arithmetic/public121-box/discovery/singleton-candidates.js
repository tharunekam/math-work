"use strict";
function product(rows,N) {
 let a=Array(N+1).fill(0);a[0]=1;
 for(let k=1;k<=9;k++){
  let b=a.slice();
  for(let j=1;j<=rows[k-1].length&&k*j<=N;j++){let s=rows[k-1][j-1]==="+"?1:-1;for(let d=k*j;d<=N;d++)b[d]+=a[d-k*j]*s;}
  a=b;
 }
 return a;
}
function ghost(a,p=1000003){let u=Array(a.length).fill(0);for(let n=1;n<a.length;n++){let v=n*a[n];for(let i=1;i<n;i++)v-=a[i]*u[n-i];u[n]=((v%p)+p)%p;}return u;}
function rowCandidates(target,k,remaining,N,options={}) {
 const {cap=1000000,stop=Infinity,initial="",emit=null,p=1000003,scalars=null}=options;
 const D=Math.floor(N/k),a=new Int8Array(D+1),u=new Int32Array(D+1),counts=Array(D+1).fill(0),last=Array(D+1).fill(0);
 a[0]=1;let visits=0,complete=true,hits=0; const mod=x=>(x%p+p)%p;
 for(let n=1;n<=D;n++)last[n]=remaining.every(d=>(n*k)%d!==0);
 function rec(n) {
   if(++visits>cap){complete=false;return;}
   let b=0;for(let i=1;i<n;i++)b-=a[i]*u[n-i];
   let fix=n<=initial.length?(initial[n-1]==="+"?1:-1):0;
   for(let s=fix||-1;s<=(fix||1);s+=2){
    a[n]=s;u[n]=mod(b+n*s);
    const residual=mod(target[n*k]-k*u[n]);if(last[n]&&residual)continue;
    if(scalars&&scalars[n*k]&&!scalars[n*k].has(residual))continue;
    counts[n]++;
    if(n<D)rec(n+1);else {++hits;if(emit)emit(a,u);if(hits>=stop)complete=false;}
    if(!complete)return;
   }
 }rec(1);return {visits,complete,hits,counts};
}
module.exports={product,ghost,rowCandidates};
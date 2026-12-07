"use strict";
function audit(){
let seed=0xfedcba98;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
const wt=x=>{let n=0;while(x){x&=x-1;n++}return n};
const pairList=m=>{const a=[];for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)a.push([i,j]);return a};
let out={templates:0,coefficientChecks:0,oldConstantChecks:0,extensionEquivalence:0,fullTetrahedronChecks:0};
const check=(x,s)=>{if(!x)throw Error(s)};
for(let m=4;m<=6;m++)for(let d=1;d<=3;d++)for(let r=1;r<=3;r++)for(let it=0;it<3;it++){
 const pp=pairList(m),n=pp.length,lim=1<<d,wN=1<<(m-d),uN=1<<(3*d);
 const w=(a,b)=>{let v=0;for(let j=0;j<n;j++){const [i,k]=pp[j];v|=((((a>>i)&1)*((b>>k)&1))^(((a>>k)&1)*((b>>i)&1)))<<j}return v};
 const W=Array.from({length:1<<m},(_,a)=>Array.from({length:1<<m},(_,b)=>w(a,b)));
 let old=0;for(let j=0;j<n;j++)if(pp[j][1]<d)old|=1<<j;
 // Choose random terms of degree <= r, with all nonlinear terms vanishing on the old exterior square.
 let terms=[];for(let j=0;j<24;j++){let degree=1+((rng()>>>16)%r),mask=0;while(wt(mask)<degree)mask|=1<<((rng()>>>16)%n);if(degree===1||(mask&~old)!==0)terms.push(mask)}
 const F=new Uint8Array(1<<n);for(let q=0;q<F.length;q++)for(const t of terms)if((q&t)===t)F[q]^=1;
 const S=(a,b,c)=>{const p=W[a][b],q=W[a][c],t=W[b][c];return F[p]^F[q]^F[t]^F[p^q^t]};
 const good=new Uint8Array(wN).fill(1);
 for(const pat of [1,3]){ // c high, or b and c high
  let table=new Uint8Array(wN*uN);
  for(let x=0;x<wN;x++)for(let u=0;u<uN;u++){
   const a=u&(lim-1),b=((u>>d)&(lim-1))^((pat&2)?x<<d:0),c=((u>>(2*d))&(lim-1))^(x<<d);
   table[u+x*uN]=S(a,b,c);
   if(table[u+x*uN])good[x]=0;
  }
  // Mobius transform on all old and new coordinates.
  for(let k=0;k<3*d+m-d;k++)for(let j=0;j<table.length;j++)if(j&(1<<k))table[j]^=table[j^(1<<k)];
  for(let j=0;j<table.length;j++){const olddeg=wt(j&(uN-1)),newdeg=wt(j>>(3*d));
   if(newdeg===0){check(!table[j],"constant coefficient must vanish");out.oldConstantChecks++}
   if(table[j])check(olddeg+newdeg<=2*r&&newdeg<=r&&newdeg>=1,"coefficient degree");
   out.coefficientChecks++;
  }
 }
 for(let x=0;x<wN;x++){
  const pts=Array.from({length:x?2*lim:lim},(_,i)=>(i&(lim-1))^((i>=lim)?x<<d:0));let g=1;
  for(let i=1;i<pts.length;i++)for(let j=i+1;j<pts.length;j++)for(let k=j+1;k<pts.length;k++){if(S(pts[i],pts[j],pts[k]))g=0;out.fullTetrahedronChecks++}
  check(g===good[x],"two pattern equivalence");out.extensionEquivalence++;
 }
 out.templates++;
}
return out;
}
console.log(JSON.stringify(audit()));

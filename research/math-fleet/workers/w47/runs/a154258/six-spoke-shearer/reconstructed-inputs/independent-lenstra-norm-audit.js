"use strict";
function nonnegative(x,m){const y=x%m;return y<0n?y+m:y;}
function invert(x,m){let u=x,v=m,a=1n,b=0n;while(v!==0n){const h=u/v;[u,v]=[v,u-h*v];[a,b]=[b,a-h*b];}if(u!==1n)throw Error("unit expected");return nonnegative(a,m);}
function upperRoot(n){let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const q=(t+n/t)/2n;if(q>=t)return t+1n;t=q;}}
function auditCoset(N,M,start,order){
 if(M**3n<=4n*N)throw Error("insufficient for strict endpoint elimination");
 const bound=upperRoot(4n*N/M),step=N%M;
 let r=BigInt(start),checks=0,near=0,small=0,unit=0,sum=0n;
 for(let j=0;j<order;j++){
  const iv=invert(r,M),rp=N*iv%M;
  if(r!==1n&&N%r===0n)throw Error("proper small divisor "+r);
  if(r===1n)unit++;else small++;
  const A=rp*iv%M,c=nonnegative((N-r*rp)/M*iv,M);
  let a=M,aNext=A,b=0n,bNext=1n,i=1;
  while(aNext>0n){
   const value=nonnegative(bNext*c,M);
   const norm=value<=M-value?value:M-value;
   if(norm<=bound){near++;throw Error("an interior lattice state needs a quadratic check: "+j+"/"+i);}
   checks++;let q=a/aNext,rem=a%aNext;
   if(i%2===0&&rem===0n){q--;rem=aNext;}
   [a,aNext]=[aNext,rem];[b,bNext]=[bNext,b-q*bNext];i++;
  }
  if(a!==1n||bNext!==-M)throw Error("Euclidean endpoint");
  sum=(sum+r)%M;r=r*step%M;
 }
 if(r!==BigInt(start))throw Error("orbit not closed");
 return {classes:order,nontrivial_small:small,unit,checks,near,bound:String(bound),residue_sum:String(sum)};
}
module.exports={auditCoset};

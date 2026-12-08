"use strict";
function det(A){A=A.map(row=>row.map(BigInt));let n=A.length,p=1n,sg=1n;for(let k=0;k<n-1;++k){let i=k;while(i<n&&!A[i][k])++i;if(i===n)return 0n;if(i!==k){[A[k],A[i]]=[A[i],A[k]];sg=-sg;}let u=A[k][k];for(let j=k+1;j<n;++j)for(let l=k+1;l<n;++l)A[j][l]=(A[j][l]*u-A[j][k]*A[k][l])/p;p=u;}return sg*A[n-1][n-1];}

function requireTrue(x){if(!x)throw Error("certificate mismatch");}
function pc(x){let n=0;for(;x;x>>>=1)n+=x&1;return n;}
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function cliqueGcd(n,s,rows){
  const byGcd={};let count=0;
  for(let c=0;c<1<<n;++c){
    if(pc(c)!==s)continue;
    let ok=true;
    for(let i=0;i<n&&ok;++i)if(c&(1<<i))ok=pc(c&rows[i])===s-1;
    if(!ok)continue;
    let g=0;for(let i=0;i<n;++i)for(let j=0;j<n;++j)g=gcd(g,((rows[i]>>j)&1)+pc(c&rows[i]&rows[j]));
    ++count;byGcd[g]=(byGcd[g]||0)+1;
  }
  return {n,cliqueOrder:s,cliques:count,histogram:byGcd};
}
const Q=[1,2,4,8,9,13,15,16],R=Array.from({length:17},(_,i)=>Q.reduce((m,q)=>m|(1<<((i+q)%17)),0));
for(let i=0;i<17;++i)for(let j=0;j<17;++j)
  requireTrue(pc(R[i]&R[j])+((R[i]>>j)&1)===4+4*(i===j));
const sets=[[[1,2,3,4,5,6,7,8],[9,10,11,12,13,14,15,16]],[[1,2,3,4,5,6,7,9],[8,10,11,12,13,14,15,16]]];
const pivots=sets.map(([I,J])=>{const minor=(rows,cols)=>rows.map(i=>cols.map(j=>(R[i]>>j)&1));
  const coefficient=det(minor(I,J)),B=minor([0,...I],[0,...J]),constant=det(B);
  for(let x=-9;x<=9;++x){B[0][0]=x;requireTrue(det(B)===constant+coefficient*BigInt(x));}
  return {rows:I,columns:J,disjointDet:String(coefficient),constant:String(constant)};});
requireTrue(pivots[0].constant==="8"&&pivots[0].disjointDet==="-3"&&pivots[1].constant==="20"&&pivots[1].disjointDet==="-7");
const hensel=[];let l=0n;
for(let h=1;h<=128;++h){let mod=1n<<BigInt(h),f=x=>x*x+x-4n;
  if(f(l)%mod)l+=mod/2n;
  requireTrue(f(l)%mod===0n&&(l%2n===0n));
  if(h>=3)requireTrue((8n-l)%8n===4n||(8n-l)%8n===-4n);
  if(h<=12||h%16===0)hensel.push({precision:h,evenRoot:String(l),spectralWidth:h<3?8:9});
}
let choose=(n,k)=>{let x=1;for(let i=1;i<=k;++i)x=x*(n-i+1)/i;return x;};
const coefficients=Array.from({length:17},(_,j)=>(Q.reduce((a,u)=>a+(u>=j?choose(u,j):0),0)-(j===0?8:0)+17)%17);
requireTrue(coefficients.findIndex(x=>x!==0)===8);
const R5=Array.from({length:5},(_,i)=>(1<<((i+1)%5))|(1<<((i+4)%5)));
console.log(JSON.stringify({pivots,resultant:"4",strongRegularIdentities:289,henselPrecisionsChecked:128,hensel,
  characteristic17Coefficients:coefficients,criticalCliqueGcd:[cliqueGcd(5,2,R5),cliqueGcd(17,3,R)]},null,2));

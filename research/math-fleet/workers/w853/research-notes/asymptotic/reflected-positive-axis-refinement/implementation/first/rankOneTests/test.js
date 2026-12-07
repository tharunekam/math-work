'use strict';
const {pureOddDirection}=require('./pure-odd-direction');
function choose(n,k){let z=1n;for(let i=1;i<=k;i++)z=z*BigInt(n-i+1)/BigInt(i);return z;}
function per(A){const N=A.length,V=Array(1<<N).fill(0n);V[0]=1n;
 for(let mask=0;mask<V.length-1;mask++){let row=0;for(let x=mask;x;x&=x-1)row++;for(let j=0;j<N;j++)if(!(mask>>j&1))V[mask|1<<j]+=V[mask]*A[row][j];}return V.at(-1);}
function test(){let profiles=0,degrees=0,strict=0,equalities=0,fact=1n;
 for(let n=2;n<=11;n++){
  const m=Math.floor(n/2);for(let pattern=0;pattern<6;pattern++){const x=Array.from({length:m},(_,i)=>BigInt(pattern===0?1:pattern===1?(i===0?1:0):1+((i*i+pattern*i+3)%pattern))),v=[...x,...(n%2?[0n]:[]),...x.slice().reverse().map(t=>-t)];
   const sq=v.reduce((s,a)=>s+a*a,0n),mx=x.reduce((s,a)=>a*a>s?a*a:s,0n),Bden=3n*sq,N=BigInt(n),scale=10n**24n;
   // The actual positive odd eigenvalue is 1/3 and B=v v^T/(3*sq).
   // The true n max_i (B^2)ii is n*mx/(9*sq).
   const lo=pureOddDirection(n,[1n,3n],[N*mx,9n*sq],scale);
   const e=Array(n+1).fill(0n);e[0]=1n;for(const a of v)for(let k=n;k>0;k--)e[k]+=a*e[k-1];
   const den=N*Bden,A=v.map(a=>v.map(b=>Bden-N*a*b));
   // The rank-one specialization polynomial in t recovers per(A) at t=1.
   let lhs=0n,bin=1n,fac=1n;for(let j=2;j<=n;j++)fac*=BigInt(j);
   for(let k=0;k<=n;k++){const sz=N**BigInt(k)*e[k]**2n,sd=Bden**BigInt(k)*choose(n,k);
    if(lo[k]*sd>scale*sz||(k%2===1&&sz!==0n))throw Error('impossible coordinate contribution');
    if(k>0){degrees++;if(lo[k]===scale*sz/sd)equalities++;else strict++;}
    lhs+=(k%2?-1n:1n)*sz*(fac/choose(n,k))*Bden**BigInt(n-k);
   }
   if(lhs!==per(A))throw Error('normalized rank-one coefficient or sign');
   profiles++;
  }
 }
 return {orders:[2,11],profiles,nonconstantDegreeChecks:degrees,exactFloors:equalities,strictLower:strict,allPermanentIdentities:true};
}
module.exports={test};
if(require.main===module)console.log(JSON.stringify(test()));

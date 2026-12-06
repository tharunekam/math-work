'use strict';
function replay(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const zero=n=>Array(n).fill(0n);
 const add=(a,b,sgn=1n)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+sgn*(b[i]||0n));
 const mul=(a,b)=>{const c=zero(a.length+b.length-1);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const rem=(a,d,s)=>{const c=zero(Math.max(a.length,d));a.forEach((v,i)=>c[i]=v);for(let i=c.length-1;i>=d;i--){c[i-d]+=s*c[i];c[i]=0n}return c.slice(0,d)};
 const mod=(a,p)=>((a%p)+p)%p;
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 const abs=a=>a<0n?-a:a;
 function prime(n){if(n<2n)return false;for(let q=2n;q*q<=n;q++)if(n%q===0n)return false;return true}
 let configs=0,comparisons=0,arithmeticChecks=0,shiftChecks=0,collisionControls=0,compositeComparisons=0,thresholdChecks=0;
 for(let d=2;d<=6;d++)for(const s of [2n,3n,5n,7n])for(let seed=0;seed<12;seed++){
   // X^d-s is Eisenstein at s. Reduced integer vectors distinguish real evaluations.
   const f=zero(d+1);f[0]=-s;f[d]=1n;
   const points=Array.from({length:6},(_,i)=>Array.from({length:2},(_,k)=>Array.from({length:d+3},(_,j)=>BigInt(((i*17+k*13+j*7+seed*11+i*j*3)%19)-9))));
   const shifted=points.map((row,i)=>row.map((a,k)=>add(a,mul(f,[BigInt(i-k),BigInt(seed+1)]))));
   const labels=[],alt=[];
   for(let i=0;i<6;i++)for(let j=0;j<6;j++){
      const u=add(points[i][0],points[j][0],-1n),v=add(points[i][1],points[j][1],-1n);
      const u1=add(shifted[i][0],shifted[j][0],-1n),v1=add(shifted[i][1],shifted[j][1],-1n);
      const a=rem(add(mul(u,u),mul(v,v)),d,s);
      const b=rem(add(mul(u1,u1),mul(v1,v1)),d,s);
      assert(eq(a,b),'representative invariance');shiftChecks++;
      assert(eq(a,rem(add(mul(rem(u,d,s),rem(u,d,s)),mul(rem(v,d,s),rem(v,d,s))),d,s)),'remainder arithmetic');arithmeticChecks++;
      labels.push(a);alt.push(b);
   }
   // Choose a tighter bound than the formal sum: the maximum difference.
   let bound=0n;for(const a of labels)for(const b of labels)for(let k=0;k<d;k++){const v=abs(a[k]-b[k]);if(v>bound)bound=v}
   let p=bound+1n;if(p<2n)p=2n;while(!prime(p))p++;
   const modular=labels.map(a=>a.map(v=>mod(v,p)));
   for(let i=0;i<labels.length;i++)for(let j=0;j<labels.length;j++){
      assert(eq(labels[i],labels[j])===eq(modular[i],modular[j]),'prime separation');comparisons++;
   }
   for(let i=0;i<6;i++)for(let k=0;k<2;k++){
      const a=points[i][k];assert(eq(rem(a,d,s).map(v=>mod(v,p)),rem(a.map(v=>mod(v,p)),d,mod(s,p)).map(v=>mod(v,p))),'coefficient map');arithmeticChecks++;
   }
   // Replay the formal sum threshold with three explicitly composite moduli.
   let B=0n;
   for(const a of labels)for(const b of labels)for(let k=0;k<d;k++)B+=abs(a[k]-b[k]);
   for(const m of [2n*(B+1n),3n*(B+1n),4n*(B+1n)]){
      assert(m>B,'sum threshold');thresholdChecks++;
      const encoded=labels.map(a=>a.map(v=>mod(v,m)));
      for(let i=0;i<labels.length;i++)for(let j=0;j<labels.length;j++){
         assert(eq(labels[i],labels[j])===eq(encoded[i],encoded[j]),'composite separation');compositeComparisons++;
      }
   }
   const a=zero(d),b=zero(d);b[0]=2n;
   assert(!eq(a,b)&&eq(a.map(v=>mod(v,2n)),b.map(v=>mod(v,2n))),'bad modulus collision');collisionControls++;
   configs++;
 }
 return {configs,comparisons,arithmeticChecks,shiftChecks,collisionControls,compositeComparisons,thresholdChecks,failures:0,method:'exact BigInt integer polynomial remainders, Eisenstein X^d-s, independent modular checks'};
}
console.log(JSON.stringify(replay(),null,2));

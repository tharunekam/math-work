'use strict';
function modpow(a,e,p){let z=1;for(a=(a%p+p)%p;e;e=Math.floor(e/2),a=a*a%p)if(e%2)z=z*a%p;return z;}
function capacity(t){let lo=t;for(let i=1;i*i<=t;i++)if(t%i===0)for(let o of [i,t/i])if(o%2)lo=Math.min(lo,(o+2*t/o-1)/2);return lo;}
function order(c,p){
 let k=p-1,n=k;for(let d=2;d*d<=n;d++)if(n%d===0){while(n%d===0)n/=d;while(k%d===0&&modpow(c,k/d,p)===1)k/=d;}
 if(n>1)while(k%n===0&&modpow(c,k/n,p)===1)k/=n;return k;
}
function run(){
 const lim=65536,pr=Array(lim+1).fill(true);pr[0]=pr[1]=false;
 for(let i=2;i*i<=lim;i++)if(pr[i])for(let k=i*i;k<=lim;k+=i)pr[k]=false;
 const counts={safeResidues:0,safeNonresidues:0,fermat:0,threeTimesPowerResidues:0,threeTimesPowerNonresidues:0,other:0};
 const cache=new Map();
 for(let p=1024;p<=lim;p++)if(pr[p]){
  let b=p-1;while(b%2===0)b/=2;const f=(p-1)/b;
  for(let c=-120;c<=120;c++){
   if(![3,5].includes((c%8+8)%8))continue;
   const t=order(c,p),qr=modpow(c,(p-1)/2,p)===1;
   if(!cache.has(t))cache.set(t,capacity(t));const L=cache.get(t);
   if(f===2&&pr[b]){
    if(t!==(qr?b:2*b)||L!==(qr?(p+1)/4:(p+5)/4))throw Error('safe');
    counts[qr?'safeResidues':'safeNonresidues']++;
   }else if(b===1){counts.fermat++;}
   else if(b===3&&f>=4){
    if(qr?L>f/2+1:t%f!==0||L<f)throw Error('Proth family');
    counts[qr?'threeTimesPowerResidues':'threeTimesPowerNonresidues']++;
   }else{if(5*L>p+10)throw Error('other');counts.other++;}
  }
 }
 return {minimumPrime:1024,maximumPrime:lim,maximumAbsoluteBase:120,cases:counts,
  handled:Object.values(counts).reduce((a,b)=>a+b,0),originalLeanVerdict:null};
}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run(),null,2));

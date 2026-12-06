'use strict';
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a<0n?-a:a;};
function verify(){
 let checks=0,steps=0,numerator=0,chains=0;
 const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n];
 function walk(i,S){
  if(S.length){
   const m=S.reduce((x,p)=>x*p,1n),phi=S.reduce((x,p)=>x*(p-1n),1n),g=gcd(m,phi),d=m/g,c=phi/g;
   for(const p of S){const a=p-1n,h=gcd(a,c),z=m/p;
    if(gcd(a,z)%(a/h)!==0n)throw Error('retention divisor');numerator++;
    if(d%p===0n){const oldPhi=phi/a,t=gcd(z,oldPhi),dd=z/t;
     if(d!==p*dd/gcd(a,dd))throw Error('deletion identity');steps++;}
    if(p===S.at(-1)){if(d%p!==0n)throw Error('largest survives');
     const rem=d/p,ell=4n*c-3n*a*rem;
     if(ell===0n||ell%h!==0n)throw Error('rational separation');checks++;}
   }
  }
  if(S.length===5)return;
  for(let j=i;j<ps.length;j++){S.push(ps[j]);walk(j+1,S);S.pop();}
 }walk(0,[]);
 for(let k=1;k<=5;k++)for(let H=20n;H<=35n;H++)for(let seed=1n;seed<=12n;seed++){
  const Q=[H],M=[];for(let i=1;i<=k;i++){Q.push(2n+(seed*BigInt(i+3)+H)%17n);M.push(1n+(H+BigInt(i)*seed)%6n);}
  // H/Q_k times prod [1/Q_i * (1+Q_i^2/(Q_{i-1}M_i))]
  // equals prod [Q_{i-1}/Q_i^2 + 1/M_i], as exact rationals.
  let ln=H,ld=Q[k],rn=1n,rd=1n;
  for(let i=1;i<=k;i++){const u=Q[i-1]*M[i-1]+Q[i]**2n;ln*=u;ld*=Q[i]*Q[i-1]*M[i-1];rn*=u;rd*=Q[i]**2n*M[i-1];}
  if(ln*rd!==rn*ld)throw Error('dyadic normalization');chains++;
 }
 return {rationalNonzeroDivisibility:checks,denominatorDeletionIdentities:steps,numeratorLossDivisibilities:numerator,exactDyadicProducts:chains,exampleExponentHundredths:[100,65,40,24,15],localSavingMarginsHundredths:[30,15,8,6]};
}
module.exports={verify};if(require.main===module)console.log(JSON.stringify(verify(),null,2));

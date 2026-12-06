'use strict';
function verify(){
 const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n],
 gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
 let chains=0,removals=0,numeratorChecks=0;
 for(let mask=1;mask<(1<<ps.length);mask++){
   const qs=ps.filter((_,j)=>(mask>>j)&1).reverse();let m=qs.reduce((a,b)=>a*b,1n),phi=qs.reduce((a,b)=>a*(b-1n),1n);
   const start=m/gcd(m,phi);let prod=1n;
   for(const q of qs){let common=gcd(m,phi),c=phi/common,d=m/common,h=gcd(c,q-1n);
     m/=q;phi/=q-1n;common=gcd(m,phi);const after=m/common,cn=phi/common;
     if(d*(q-1n)!==after*q*h)throw Error('denominator transition');
     prod*=h;if(start<after*prod)throw Error('accumulated denominator lower bound');removals++;
     for(const [a,b] of [[3n,4n],[5n,8n]]){if(cn*b===a*after)throw Error('nonattained center');numeratorChecks++;}
   }chains++;
 }
 return {chains,exact_deleted_denominators:removals,nonattainment_checks:numeratorChecks,original_verdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));

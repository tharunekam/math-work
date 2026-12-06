'use strict';
function verify(){
 const primes=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n];
 function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
 let deletion=0,loss=0,cancel=0,subs=0;
 for(let mask=1;mask<1<<primes.length;mask++){const a=primes.filter((_,j)=>mask>>j&1);
   const m=a.reduce((x,y)=>x*y,1n),F=a.reduce((x,y)=>x*(y-1n),1n),G=gcd(m,F),c=F/G,d=m/G;
   for(const p of a){
    const z=m/p,A=p-1n,l=A/gcd(c,A);
    if(gcd(A,z)%l)throw Error('numerator loss');
    if(l>1n)loss++;
    if(d%p){if(!a.some(r=>r>p&&(r-1n)%p===0n))throw Error('cancelled prime lacks parent');cancel++;}
    // Relative probabilities are V(H)/phi(m) and V(H)/phi(z).
    if(F!==A*a.filter(r=>r!==p).reduce((x,y)=>x*(y-1n),1n))throw Error('deletion likelihood');deletion++;
   }subs++;
 }
 return {subsets:subs,arbitrary_deletions:deletion,nontrivial_numerator_losses:loss,cancelled_selected_prime_occurrences:cancel,root_verdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));

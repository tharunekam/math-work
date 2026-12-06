'use strict';
function verify(){
 const gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a<0n?-a:a;};
 const ps=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n,41n,43n,47n,53n,59n];
 let deletions=0,identities=0,strict=0,windows=0;
 function visit(index,m,phi){
   for(let j=index;j<ps.length;j++){
     const q=ps[j],full=m*q,F=phi*(q-1n),common=gcd(full,F),c=F/common,d=full/common;
     if(d%q!==0n)throw Error('largest selected prime cancelled');
     const t=d/q,h=gcd(c,q-1n),v=(q-1n)/h;
     const D=m/gcd(m,phi);
     if(D!==t*v||m%v||h*v+1n!==q)throw Error('peeled denominator');
     deletions++;
     for(const [a,b] of [[3n,4n],[5n,8n]]){
       const k=b*c-a*d,y=a*t+k;
       if(!k||!y||y%h||b*phi===a*m)throw Error('rational nonattainment or divisibility');
       identities++;
       if((k<0n?-k:k)*59n<=b*d){
         windows++;if(h>(a+b)*t)throw Error('window cofactor inequality');
         if(t<h)strict++;
       }
     }
     visit(j+1,full,F);
   }
 }
 visit(0,1n,1n);
 return {largest_prime_deletions:deletions,rational_center_checks:identities,finite_windows:windows,
 finite_windows_with_t_smaller_than_h:strict,prime_max:'59',analytic_thresholds:{prime_power:'1/2 strict',absolute:'1/3 strict',marked_denominator:'3u/2 minus epsilon',signed_shell_at_30_over_43:'2/43 before epsilon'},root_verdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));

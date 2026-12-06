'use strict';
// Exact integer checks for the three rational bounds, the active cone faces,
// and divisor coverage in a finite exhaustive model of the prefix argument.
function verify(){
 const check=(x,msg)=>{if(!x)throw Error(msg);},gcd=(u,v)=>v?gcd(v,u%v):u;
 const primes=Array.from({length:46},(_,i)=>i+2).filter(p=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true;});
 let lists=0,scaleChecks=0,maxJump=0;
 for(let mask=1;mask<1<<primes.length;mask++){
   const ps=primes.filter((_,i)=>mask>>i&1),z=ps.reduce((a,b)=>a*b,1);
   if(!Number.isSafeInteger(z)||z>10000000)continue;
   let pref=1,divs=[1],gap=1;
   for(const p of ps){gap=Math.max(gap,Math.ceil(p/pref));pref*=p;divs=divs.concat(divs.map(d=>d*p));}
   divs.sort((a,b)=>a-b);for(let i=1;i<divs.length;i++){
     check(divs[i]<=gap*divs[i-1],'prefix divisor gap');scaleChecks++;
   }
   maxJump=Math.max(gap,maxJump);lists++;
 }
 check(13*55>17*42,'absolute improvement');
 check(30*206>143*43,'mark cutoff');
 check(30*16-43*11===7,'signed-shell exponent');
 check(143*206===206*143 && 11*13*(2*143-206)===16*5*143,'transition');
 const rays=[];
 // beta,s,kappa,rho,mu in units of 1/den. Necessary, homogeneous inequalities
 // within the bad-dyad cone. The center case splits at rho=kappa.
 for(let B=1;B<=40;B++)for(let S=0;2*S<B;S++)for(let R=0;R<=3*S-B;R++)
 for(let U=0;R+2*U<=3*S-B;U++)for(let K=0;K<=S;K++){
   const g=B-2*S,Z=g+R+U;
   if(K>=R?U-R<g:R+U<g+2*K)continue;
   if(4*R+6*U+Math.max(0,Z-6*U)>10*S-4*B)continue;
   const H=B+S-K;if(H<=0||B>H)continue;
   check(29*S>=13*B && 42*S>=13*H,'absolute cone');
   if(206*B>=143*H)check(11*S>=5*B,'large mark cone');
   rays.push([B,S,K,R,U]);}
 const at=[29,13,0,2,1],g=29-26;
 check(at[3]+at[4]===g&&2*at[3]+3*at[4]===5*13-2*29,'absolute tight ray');
 return {squarefree_products:lists,consecutive_divisor_checks:scaleChecks,largest_tested_gap:maxJump,feasible_integral_cone_points:rays.length,tight_normalized_ray:at,absolute_threshold:'13/42',all_prime_relative:'13/29',large_prime_relative:'5/11',start:'143/206',signed_shell_at_30_over_43:'7/473',root_verdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(),null,2));

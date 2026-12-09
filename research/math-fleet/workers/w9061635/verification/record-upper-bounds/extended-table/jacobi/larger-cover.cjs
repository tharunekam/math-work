"use strict";
function exactCover(B) {
 const M=B.reduce((a,p)=>a*p,1), ids=[];
 for(const p of B){const d=M/p;let t=1;while((d*t)%p!==1)t++;ids.push(t*d);}
 const residues=[0];
 for(const e of ids){for(let i=0,n=residues.length;i<n;i++)residues.push((residues[i]+e)%M);}
 let C=0, coefficient=0,units=0;const samples=[];
 for(let a=1;a<M;a++){
   if(B.some(p=>a%p===0))continue;
   units++;let min=M;
   for(let i=1;i<residues.length;i++){const x=a*residues[i]%M;if(x<min)min=x;}
   if(min>C){C=min;coefficient=a;}
 }
 let old=1,cur=0,r=coefficient,z=M;
 while(z){const q=Math.floor(r/z);[r,z]=[z,r-q*z];[old,cur]=[cur,old-q*cur];}
 const worst=(old%M+M)%M;
 return {B,M,C,worst,unit_multiplier:coefficient,units,nonzero_idempotents:residues.length-1,
   accept_j_for_worst:(worst*C%M)*(worst*C%M-1)%M===0};
}
for(const primes of [[3,5,7,11,13,17],[3,5,7,11,13,17,19]])console.log(JSON.stringify(exactCover(primes)));

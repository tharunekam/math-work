/* Exact restricted-support rational experiment; not a universal theorem. */
"use strict";
function restrictedHalfExact(nums,support){
 const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
 const w=nums.map(BigInt),D=w.reduce((a,b)=>a+b,0n);
 if(w.length!==16||D<=0n||w.some(n=>n<0n))throw Error("invalid weights");
 const mass=Array(65536).fill(0n),inner=Array(65536).fill(0n);
 for(let m=1;m<65536;m++){const b=m&-m,i=31-Math.clz32(b),r=m^b;mass[m]=mass[r]+w[i];inner[m]=inner[r]+w[i]*mass[r&nb[i]];}
 let best=null,witness=null,count=0;
 for(let m=0;m<65536;m++){if(m&~support)continue;const r=D-2n*mass[m];if(r<0n)continue;
 for(let j=0;j<16;j++){if(!(support&(1<<j))||(m&(1<<j))||r>2n*w[j])continue;count++;
 const h=8n*inner[m]+4n*r*mass[m&nb[j]];
 if(best===null||h<best){best=h;witness={mask:m,pivot:j,residual_over_2D:r.toString()};}
 }}
 return {support,numerators:w.map(String),denominator:D.toString(),energy_denominator:(4n*D*D).toString(),minimum_half_numerator:best?.toString(),witness,feasible_masks:count,meets_threshold:best!==null&&25n*best<=4n*D*D,scope:"restricted-support finite rational instance only"};
}
if(typeof module!=="undefined") module.exports={restrictedHalfExact};

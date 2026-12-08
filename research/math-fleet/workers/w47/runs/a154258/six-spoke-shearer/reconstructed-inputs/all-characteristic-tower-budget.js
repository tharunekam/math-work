"use strict";
function auditableTowerBudget(L,w) {
 if(L%6n || w<4n)throw Error("invalid base or cube cutoff");
 const R=w**3n,ell=BigInt((R*R/9n).toString(2).length-1);
 if(9n*(1n<<ell)>R*R||9n*(1n<<(ell+1n))<=R*R)throw Error("binary order");
 const chord=20n*ell,degree=7n*L;
 const C=degree>chord?degree:chord;
 const total=chord*w*w,charged=48n*chord+80n*C*w;
 function gcd(a,b){return b?gcd(b,a%b):a;}
 const g=gcd(total,charged),upper=[charged/g,total/g],lower=[(total-charged)/g,total/g];
 const ok=lower[0]>0n;
 // Independent integer test of the two alternatives in the prime census.
 const direct=48n+80n*w<w*w && 960n*ell+560n*L*w<20n*ell*w*w;
 if(ok!==direct || 2n*4n**3n<=5n**3n || 4n*2n**3n<=3n**3n)throw Error("arithmetic disagreement");
 return {base_period:String(L),cube_root_cutoff:String(w),first_admitted_excess:String(R),
   floor_log_lower_prime_product:String(ell),bad_fraction:upper.map(String),
   surviving_fraction:lower.map(String),strictly_positive:ok};
}
if(require.main===module){
 const c=auditableTowerBudget(6n*6685349671n,6000000000n);
 if(!c.strictly_positive)throw Error("cover budget failed");
 console.log(JSON.stringify(c,null,2));
}
module.exports={auditableTowerBudget};

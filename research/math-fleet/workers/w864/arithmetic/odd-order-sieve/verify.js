"use strict";
const factors={...require("../inverse-700/components.json"),...require("../inverse-700-completion/components.json")};
function verify(full,complement) {
 const max=700,least=new Uint32Array(max*max+1);
 for(let p=2;p<least.length;p++)if(!least[p])for(let n=p;n<least.length;n+=p)if(!least[n])least[n]=p;
 function divisors(n,omitLargest) {
   const list=[];for(let e=1;e*e<=n;e++)if(n%e===0){list.push(e);if(e*e!==n)list.push(n/e);}
   const powers=new Map();
   for(const e of list)if(!omitLargest||e!==n)for(const s of factors[e]){
     const p=BigInt(s);if(p%24n===1n&&BigInt(n)%p!==0n)powers.set(p,(powers.get(p)||0)+1);
   }
   let all=[1n];for(const [p,a]of powers){const prior=all.slice();let z=1n;for(let i=1;i<=a;i++){z*=p;for(const u of prior)all.push(u*z);}}
   return all;
 }
 let checked=0;const allowed=[];
 for(let n=5;n<least.length;n+=2){
   if(n%3===0||least[n]===n||n/least[n]>max)continue;
   checked++;
   const d=BigInt(n),fits=divisors(n,true).filter(x=>(2n*x-1n)%d===0n);
   if(fits.length)allowed.push({order:n,properPart:fits.map(String).sort()});
 }
 if(checked!==full.tested||checked-allowed.length!==full.excluded||String(allowed.map(v=>v.order))!==String(full.survivors))throw Error("proper factors");
 const trial=[];for(let p=5;p<=complement.bound;p+=2){
   let composite=false;for(let j=3;j*j<=p;j+=2)if(p%j===0){composite=true;break;}
   if(!composite)trial.push(p);
 }
 let pairs=0,unrestrictedOmissions=0,emptyWithinBound=0,row=0;
 for(let m=1;m<=max;m+=2){
   if(m%3===0)continue;
   const values=divisors(m,false),r=complement.rows[row++];
   const constraints=values.map(v=>2n*v-1n),ceiling=constraints.reduce((a,b)=>a>b?a:b);
   if(r.m!==m||values.length!==r.divisors||String(ceiling)!==r.ceiling)throw Error("denominator "+m);
   // The product has exactly the union of possible prime divisors.
   const product=constraints.reduce((a,b)=>a*b,1n),ps=trial.filter(p=>m%p&&product%BigInt(p)===0n);
   if(String(ps)!==String(r.primes))throw Error("prime list "+m);
   pairs+=ps.length;if(values.length===1)unrestrictedOmissions++;if(!ps.length)emptyWithinBound++;
 }
 if(row!==complement.rows.length)throw Error("coverage");
 return {checked,excluded:checked-allowed.length,allowed,cofactorCount:row,primeLimit:complement.bound,possibleCofactorPrimePairs:pairs,allPrimeExclusions:unrestrictedOmissions,emptyWithinBound,rootVerdict:null};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify(require("./proper-order.json"),require("./prime-cofactors.json")),null,2));

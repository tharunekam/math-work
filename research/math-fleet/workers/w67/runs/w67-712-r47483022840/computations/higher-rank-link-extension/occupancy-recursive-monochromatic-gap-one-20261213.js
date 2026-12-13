// Exact regression for recursive monochromatic completion and gap-one optimum.
// Usage: node occupancy-recursive-monochromatic-gap-one-20261213.js omitted-triple-receipt.json
const assert=require("node:assert/strict");
const gcd=(a,b)=>b?gcd(b,a%b):a;
function reduced(a,b){const g=gcd(a,b);return [a/g,b/g]}
function sign(r,q){return r*q*(q**(r-1n)-1n)-(r*(q-r+1n)+1n)*((q+1n)**(r-1n)-1n)}
function optimum(r){return r*r*(r-1n)/2n-(r+1n)/3n}
function evaluate(prior){
let exactSigns=0, exhaustive=0, endpoints=0, ranks=[];
for(let r=3n;r<=100n;r++){
 const q=optimum(r); assert(sign(r,q)<0n);assert(r===3n?sign(r,q-1n)===0n:sign(r,q-1n)>0n);exactSigns+=2;
 if(r>=4n){const N=r*r*(r-1n)/2n,B=(r+1n)/3n;
  for(const x of [r+2n,N-B]){
   const bracket3=3n*(N-x)*x-N*(r-2n);
   assert(bracket3*x**(r-3n)>3n*(r*(r-1n)-1n));endpoints++;
  }
 }
 if(r<=12n)for(let n=r+1n;n<=q+10n;n++){
  const s=sign(r,n);assert(n<q?(r===3n&&n===7n?s===0n:s>0n):s<0n);exhaustive++;
 }
 if(r<=12n){let num=1n,den=q**r;for(let i=0n;i<r;i++)num*=q-i;
 for(let j=1n;j<=q-r;j++){num*=r*j;den*=r*j+1n;[num,den]=reduced(num,den)}
 let [u,v]=reduced(num*q**(r-1n),den*(q**(r-1n)-1n));
 ranks.push({r:Number(r),q:Number(q),lower30:String(u*10n**30n/v),...(r<=5n?{exact:String(u)+"/"+String(v)}:{})});
 }
}
const omitted=prior.results.map(({r,k,q,lower})=>{let [a,b]=lower.split("/").map(BigInt);const z=BigInt(q)**BigInt(r-1);let [u,v]=reduced(a*z,b*(z-1n));assert(u*b>a*v);return {r,k,q,exact:String(u)+"/"+String(v),lower30:String(u*10n**30n/v)}});
assert(ranks[0].exact==="243/728");
return {exactSigns,exhaustive,endpoints,ranks,omitted,root_status:"IN_PROGRESS"};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(evaluate(JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"))),null,2));

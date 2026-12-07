"use strict";
const assert=require("node:assert/strict");
function spfTo(N){
 const f=new Uint32Array(N+1);
 for(let i=2;i<=N;i++)if(!f[i]){
  f[i]=i;if(i*i<=N)for(let j=i*i;j<=N;j+=i)if(!f[j])f[j]=i;
 }
 return f;
}
function factors(n,f){const a=[];while(n>1){const p=f[n];a.push(p);while(n%p===0)n/=p;}return a;}
function mobiusDivisors(ps){
 let rows=[[1,1]];for(const p of ps){const next=[];for(const [e,sg] of rows)next.push([e,-sg],[e*p,sg]);rows=next;}return rows;
}
function tables(q){
 const powers=[1];let v=3%q;while(v!==1){powers.push(v);v=3*v%q;}
 const fourth=new Set();for(let a=0;a<q;a++)fourth.add((a*a%q)**2%q);
 const inv=Array(q).fill(0);inv[1]=1;for(let i=2;i<q;i++)inv[i]=(q-Math.floor(q/i)*inv[q%i]%q)%q;
 return {q,powers,order:powers.length,fourth,inv};
}
function residue(mod,m,terms){
 let n=1,d=1;
 for(const [k,sg] of terms){
  const z=(mod.powers[(k*m)%mod.order]+mod.q-1)%mod.q;
  if(!z)throw Error("unexpected vanishing factor");
  if(sg===1)n=n*z%mod.q;else d=d*z%mod.q;
 }
 return n*mod.inv[d]%mod.q;
}
function exact(d,f){let num=1n,den=1n,p=(d%8===0?[...new Set([2,...factors(d/8,f)])]:factors(d,f)),rad=p.reduce((a,b)=>a*b,1);
 for(const [k,sg] of mobiusDivisors(p)){
  const z=3n**BigInt(k*(d/rad))-1n;if(sg===1)num*=z;else den*=z;
 }assert.equal(num%den,0n);return num/den;
}
function main(N){
 const f=spfTo(Math.max(1200,Math.ceil(N/8))),mods=[];for(let p=5;p<=900;p+=4)if(f[p]===p)mods.push(tables(p));
 const rejected=mods.map(()=>0),unresolved=[];let admitted=0,checkedResidues=0,smallExact=0;
 for(let d=2;d<=1200;d++){
  const ps=(d%8===0?[...new Set([2,...factors(d/8,f)])]:factors(d,f)),m=d/ps.reduce((a,b)=>a*b,1);let value=exact(d,f)-1n,v=0;
  while(value%3n===0n){value/=3n;v++;}assert.equal(v,m);assert.equal(value%3n,ps.length%2?1n:2n);
 }

 for(let d=8;d<=N;d+=8){
  const ps=(d%8===0?[...new Set([2,...factors(d/8,f)])]:factors(d,f));if(ps.length<3||ps.length%2===0)continue;
  admitted++;const rad=ps.reduce((a,b)=>a*b,1),m=d/rad,terms=mobiusDivisors(ps);
  const truth=d<=1600?exact(d,f):null;if(truth!==null)smallExact++;
  let found=false;
  for(let j=0;j<mods.length;j++){
   const mod=mods[j];if(d%mod.order===0)continue;
   const v=residue(mod,m,terms);checkedResidues++;
   if(truth!==null)assert.equal(Number(truth%BigInt(mod.q)),v);
   if(!mod.fourth.has((v+mod.q-1)%mod.q)){rejected[j]++;found=true;break;}
  }
  if(!found)unresolved.push(d);
 }
 const exactRemaining=[];
 for(const d of unresolved){
  const z=exact(d,f)-1n;
  // Newton iteration replaces bisection for the rare very large values.
  let x=1n<<BigInt(Math.ceil(z.toString(2).length/4));
  while(true){const y=(3n*x+z/(x*x*x))/4n;if(y>=x)break;x=y;}
  if(!(x**4n<=z&&(x+1n)**4n>z))throw Error("fourth root bracket");
  exactRemaining.push({d,fourthPower:x**4n===z});
 }
 return {inclusiveIndexLimit:N,valuationCrossChecks:1199,eligibleIndices:admitted,checkedResidues,smallExactCrossChecks:smallExact,
  rejectedByResidue:rejected.reduce((a,b)=>a+b,0),firstObstructions:mods.flatMap((q,i)=>rejected[i]?[[q.q,rejected[i]]]:[]),
  exactRemaining,potentialQuarticPlusOnes:exactRemaining.filter(x=>x.fourthPower).map(x=>x.d)};
}
console.log(JSON.stringify(main(200000000),null,2));

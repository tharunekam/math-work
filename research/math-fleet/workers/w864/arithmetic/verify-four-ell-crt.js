"use strict";
// Enumerate D and its four solutions at every selected prime, lifting each
// previous residue with one linear congruence. The stored result is only compared at the end.
function verify(primes) {
 const inv=(a,p)=>{let t=0n,nt=1n,r=p,nr=a%p;while(nr!==0n){const q=r/nr;[t,nt]=[nt,t-q*nt];[r,nr]=[nr,r-q*nr];}if(r!==1n)throw Error("nonunit");return (t%p+p)%p;};
 const modPow=(a,e,p)=>{let r=1n;for(const bit of e.toString(2)){r=r*r%p;if(bit==="1")r=r*a%p;}return r;};
 const out=new Map();let checked=0;
 function visit(i,D,x){
   if(i===primes.length){if(D===1n)return;checked++;
     if(x>1n&&(D-1n)%x===0n){if(modPow(4n*x,4n,D)!==D-1n)throw Error("final residue");
       const k=String(x);if(!out.has(k))out.set(k,[]);out.get(k).push(String(D));}
     return;
   }
   visit(i+1,D,x);
   const p=primes[i],info=paths[i].get(D);let v=info;
   if(v===undefined){v=inv(D,p);paths[i].set(D,v);}
   for(const y of roots[i]){const t=(((y-x)%p+p)%p)*v%p;visit(i+1,D*p,x+D*t);}
 }
 const paths=primes.map(()=>new Map()),roots=primes.map(p=>{
   let b=p-2n;while(modPow(b,(p-1n)/2n,p)!==p-1n)b--;
   const w=modPow(b,(p-1n)/8n,p),i=inv(4n,p);let r=[1n,3n,5n,7n].map(j=>i*modPow(w,j,p)%p);
   if(r.some(x=>modPow(4n*x,4n,p)!==p-1n)||new Set(r).size!==4)throw Error("local roots");return r;
 });
 visit(0,1n,0n);
 return {checked,candidates:Object.fromEntries(out)};
}
module.exports={verify};
if(require.main===module){
 const supplied=require("./four-ell-crt-result.json");
 const r=verify(supplied.primeFactors.map(BigInt).reverse());
 const ordered=o=>Object.keys(o).sort().map(k=>[k,o[k].slice().sort()]);
 if(r.checked!==supplied.visited||JSON.stringify(ordered(r.candidates))!==JSON.stringify(ordered(supplied.candidates)))throw Error("independent enumeration mismatch");
 console.log(JSON.stringify(r,null,2));
}

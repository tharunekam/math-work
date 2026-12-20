// Exact arithmetic screen for the translation-invariant affine matching ansatz.
// Run: node translation_frobenius_audit.mjs
const bound = 10000;
function isPrime(n) { if (n<2) return false; for(let d=2;d*d<=n;d++) if(n%d===0) return false; return true; }
function factors(n) { const f=[]; for(let d=2;d*d<=n;d++) if(n%d===0) {let a=0;while(n%d===0){a++;n/=d;}f.push([d,a]);} if(n>1) f.push([n,1]);return f; }
function ord(l,p) {let a=l%p, j=1;while(a!==1){a=a*l%p;j++;if(j>=p) throw Error("order");}return j;}
const out={bound,fields:0,modFourAllowed:0,priorNormAllowed:0,newAllowed:0,newExclusions:[],positiveControls:[]};
for(let p=3;p<=bound;p+=2) if(isPrime(p)) for(let q=p;q<=bound;q*=p) {
 if(q<5) continue;
 out.fields++;
 if(q%4!==3) continue;
 out.modFourAllowed++;
 const bad=factors(q+1).map(([l,a])=>[l,a,ord(l,p)]).filter(([l,a,o])=>o%2===0);
 if(bad.some(([l,a])=>a%2===1)) continue;
 out.priorNormAllowed++;
 if(bad.length===0) out.newAllowed++;
 else out.newExclusions.push({q,p,bad});
}
// A second screen tests Frobenius reaching -1 by modular iteration,
// independently of the multiplicative order calculation.
let count=0;
for(let p=3;p<=bound;p+=2) if(isPrime(p)) for(let q=p;q<=bound;q*=p) {
 if(q<5||q%4!==3) continue;
 let forbidden=false;
 for(const [l] of factors(q+1)){
   let z=1;
   do {z=z*l%p;if(z===p-1){forbidden=true;break;}} while(z!==1);
 }
 if(!forbidden) count++;
}
if(count!==out.newAllowed) throw Error("independent sieve mismatch");
// Verify the exact ordered-difference conditions, all projection histograms,
// and the product argument on both q=7 examples (and q=3 control).
const mod=(x,q)=>((x%q)+q)%q;
for(const [q,F] of [[3,x=>0],[7,x=>2*x**4],[7,x=>-2*x**4]]) {
 const f=x=>mod(F(x),q);
 let diffChecks=0, histogramChecks=0, productChecks=0, evenProjections=[];
 for(let r=1;r<q;r++){
   const ds=[];
   for(let x=1;x<q;x++){let y=mod(x-r,q);if(y)ds.push(mod(f(x)-f(y),q));}
   if(new Set(ds).size!==q-2||ds.includes(r)||ds.includes(q-r)) throw Error("difference");
   diffChecks+=ds.length;
 }
 for(let t=0;t<q;t++){
   let ns=Array(q).fill(0);
   for(let x=1;x<q;x++)ns[mod(f(x)+t*x,q)]++;
   if(t===1||t===q-1){if(ns[0]!==0||ns.slice(1).some(n=>n!==1))throw Error("permutation");continue;}
   if(ns.reduce((a,n)=>a+n*(n-1),0)!==q-1)throw Error("collisions");
   for(let z=0;z<q;z++){
     let c=ns.reduce((a,n,i)=>a+n*ns[mod(i-z,q)],0);
     if(c!==(z===0?2*q-2:q-3))throw Error("autocorrelation");
     histogramChecks++;
   }
   if(ns.every(n=>n%2===0))evenProjections.push(t);
 }
 for(let x=1;x<q;x++){
   let a=1,b=1,c=1;
   for(let y=1;y<q;y++)if(x!==y){
     a=mod(a*(x-y),q);
     b=mod(b*(f(x)-x-f(y)+y),q);
     c=mod(c*(f(x)+x-f(y)-y),q);
   }
   if(mod(a*x,q)!==q-1||mod(b*(f(x)-x),q)!==q-1||mod(c*(f(x)+x),q)!==q-1)throw Error("derivative");
   productChecks+=3;
 }
 if(q>3&&evenProjections.length===q-2)throw Error("arc contradiction");
 out.positiveControls.push({q,diffChecks,histogramChecks,productChecks,evenProjections});
}
console.log(JSON.stringify(out,null,2));

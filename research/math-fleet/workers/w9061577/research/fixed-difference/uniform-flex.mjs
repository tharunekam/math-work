function rejectFlex(p,r,N=210768){
 const mod=x=>(x%p+p)%p,A=mod(6*(r%p)*(r%p)-2),n=N%p;
 // Infinity: j nonzero, z/j=A must be a root of t^3+2.
 if(mod(A*A*A+2)===0)return false;
 const by=Array.from({length:p},()=>[]);
 for(let z=0;z<p;z++)by[mod(z*z*z-z)].push(z);
 for(let j=0;j<p;j++)for(const z of by[mod(n-2*j*j*j-A*j)]){
   if(mod(6*A*j*j*z-6*j*z*z-18*n*j*z-2*j-A*A*z)===0)return false;
 }
 return true;
}
const N=210768, stop=700;
if (!(6*(stop+1)**2-2 >= 13*N && 169>162)) throw Error("archimedean cutoff invalid");
const primes=[];
for(let p=5;p<=71;p++){let ok=true;for(let q=2;q*q<=p;q++)if(p%q===0)ok=false;if(ok)primes.push(p);}
const certificate=[],counts={};
for(let r=0;r<=stop;r++){
  const p=primes.find(p=>rejectFlex(p,r,N));
  if(!p)throw Error("uncovered r="+r);
  certificate.push(p);
  counts[p]=(counts[p]||0)+1;
}
console.log(JSON.stringify({N,first:0,last:stop,exclusions:certificate.length,maximumPrime:Math.max(...certificate),counts}));

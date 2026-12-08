/** Reduce an integral basis of a residue lattice with norm x²+5y². */
function gauss(r,p) {
 const abs=x=>x<0n?-x:x;
 const dot=(u,v)=>u[0]*v[0]+5n*u[1]*v[1];
 let u=[r,0n],v=[p%r,1n],steps=0;
 for(;;){
   if(dot(v,v)<dot(u,u))[u,v]=[v,u];
   const n=dot(u,u),z=dot(u,v);
   if(2n*abs(z)<=n)break;
   const c=(z<0n?-1n:1n)*((2n*abs(z)+n)/(2n*n));
   v=[v[0]-c*u[0],v[1]-c*u[1]]; ++steps;
 }
 if(dot(u,u)!==r || (u[0]-p*u[1])%r!==0n)throw Error('unreduced norm');
 return [u,steps];
}
function gcd(a,b){while(b!==0n)[a,b]=[b,a%b];return a<0n?-a:a;}
function primeFactors(n,primes) {
 const fs=[];
 for(const q of primes){if(q*q>n)break;while(n%q===0){fs.push(q);n/=q;}}
 if(n>1)fs.push(n);
 return fs;
}
function divisors(fs) {
 let out=[1],i=0;
 while(i<fs.length){
   const q=fs[i],before=out.slice();let f=1;
   do{f*=q;for(const d of before)out.push(f*d);++i;}while(i<fs.length&&fs[i]===q);
 }
 return out.sort((a,b)=>a-b);
}
export function verify(limit=10000){
 const cap=limit*60+1,sieve=new Uint8Array(cap+1),primes=[];
 for(let q=2;q<=cap;++q)if(!sieve[q]){
  primes.push(q);if(q*q<=cap)for(let j=q*q;j<=cap;j+=q)sieve[j]=1;
 }
 let trueCases=0,factors=0,maxIterations=0,largest=0,nonreal=0;
 const sample=[];
 for(let k=0;k<=limit;++k){
  const P=60*k+1,orig=[(P+1)/2,(P+5)/6,(P*P+5)/6];const fs=[];
  for(const n of orig){const f=primeFactors(n,primes);if(f.some(q=>q%5!==1))break;fs.push(f);}
  if(fs.length!==3)continue;
  ++trueCases; const p=BigInt(P),N=BigInt(orig[2]),x=(p+5n)/6n,y=(1n-p)/6n;
  for(const d of divisors(fs[2])){
   const r=BigInt(d),[[a,b],steps]=gauss(r,p);
   const C=x*a+5n*y*b,E=y*a-x*b;
   if(C%r!==0n||E%r!==0n)throw Error('alignment');
   const c=C/r,e=E/r;
   if(a*c-5n*b*e!==x||a*e+b*c!==y||c*c+5n*e*e!==N/r)throw Error('factor multiplication');
   if(gcd(a,b)!==1n||gcd(c,e)!==1n)throw Error('imprimitive representation');
   ++factors;if(b!==0n&&e!==0n)++nonreal;
   maxIterations=Math.max(maxIterations,steps);largest=Math.max(largest,d);
   if(sample.length<8&&r>1n&&r<N&&b!==0n&&e!==0n)sample.push({P,d,a:Number(a),b:Number(b),c:Number(c),e:Number(e)});
  }
 }
 return {pMax:cap,adaptiveInputs:trueCases,divisors:factors,largestDivisor:largest,maxGaussIterations:maxIterations,
   factorizationsWithBothImaginaryPartsNonzero:nonreal,sample};
}

console.log(JSON.stringify(verify(),null,2));

function incidence() {
 const gcd=(a,b)=>b?gcd(b,a%b):a, mod=(x,n)=>(x%n+n)%n;
 const n=60, units=Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1), out=[];
 for(let a=1;a<n;a++)for(let b=1;b<n;b++){
  const c=mod(b-a,n),k=n/gcd(c,n); if(k<3||k>5)continue;
  // Since cos is decreasing for angles in [0,pi], comparing chords needs integers only.
  const abs=q=>Math.min(mod(q,n),mod(-q,n));
  if(units.every(t=>abs(a*t)<abs(c*t)&&abs(b*t)<abs(c*t)))out.push([a,b,k]);
 }
 return out;
}
console.log(JSON.stringify(incidence(), null, 2));

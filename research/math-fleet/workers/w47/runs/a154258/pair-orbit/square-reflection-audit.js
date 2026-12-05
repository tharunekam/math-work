// Exact square-coordinate fiber audit: run node square-reflection-audit.js 4999
function squareAudit(B) {
 const primes=[]; for(let p=3;p<=B;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break}if(ok)primes.push(p)}
 let periods=0, cosets=0, indices=0, halfNeg=0, histogram={1:0,2:0,3:0,4:0}, fullHistogram={1:0,2:0,3:0,4:0}; let noHalf=0;
 for(const p of primes){
  const v=[];let a=0,b=1;do{v.push(a);let c=(a+b)%p;a=b;b=c}while(a!==0||b!==1);
  const T=v.length;if(T%2)throw Error("odd period "+p);periods+=T;const h=T/2;
  const neg=v[h]===0&&v[(h+1)%T]===p-1;if(neg){halfNeg++;if(h%2)throw Error("odd half "+p)}else noHalf++;
  const sq=v.map(x=>x*x%p);
  for(let g=2;g<=T;g+=2)if(T%g===0){
   const bins=new Map(), maxes=Array(g).fill(0);
   for(let i=0;i<T;i++){const k=(i%g)*p+sq[i];let z=bins.get(k);if(!z){z=[];bins.set(k,z)}z.push(i)}
   for(let i=0;i<T;i++){
    const pred=new Set([i,(T-i)%T]);if(neg){pred.add((i+h)%T);pred.add((h+T-i)%T)}
    const exact=[...pred].filter(j=>j%g===i%g).sort((x,y)=>x-y);
    const actual=bins.get((i%g)*p+sq[i]);
    if(exact.length!==actual.length||exact.some((x,k)=>x!==actual[k]))throw Error(JSON.stringify({p,T,g,i,exact,actual}));
    indices++;maxes[i%g]=Math.max(maxes[i%g],exact.length);
    if(g===2)fullHistogram[exact.length]++;
   }
   for(const m of maxes)histogram[m]++;cosets+=g;
  }
 }
 return {bound:B,primes:primes.length,periods,halfNeg,noHalf,cosets,indices,histogram,fullHistogram}
}
console.log(JSON.stringify(squareAudit(Number(process.argv[2]||4999)),null,2));
// Executed receipt: {"bound":4999,"primes":668,"periods":1842292,"halfNeg":446,"noHalf":222,"cosets":3481254,"indices":19788554,"histogram":{"1":2267844,"2":1208335,"3":0,"4":5075},"fullHistogram":{"1":444,"2":341260,"3":0,"4":1500588}}

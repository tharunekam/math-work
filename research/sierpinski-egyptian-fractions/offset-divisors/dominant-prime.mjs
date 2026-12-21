/** Directly replay every divisor at q chosen just above each proved threshold. */
function divisors(n) {
  let f = 2, out = [1];
  while (f*f <= n) {
    const basis = out.slice();
    let e = 1;
    while (n % f === 0) {
      n /= f; e *= f;
      for (const a of basis) out.push(a*e);
    }
    f += f===2 ? 1 : 2;
  }
  if (n > 1) out = out.concat(out.map(a=>a*n));
  return out.sort((a,b)=>a-b);
}
function powmod(a,e,n) {
  let v=1n;
  for (a%=n;e>0n;e>>=1n,a=a*a%n) if (e&1n) v=v*a%n;
  return v;
}
function isPrime(n) {
  if (n>=2n**64n) throw Error('outside 64-bit deterministic range');
  if(n<2n) return false;
  if(n%2n===0n) return n===2n;
  let e=n-1n,h=0;
  while((e&1n)===0n){e>>=1n;++h;}
  for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
    if(a%n===0n) continue;
    let z=powmod(a,e,n);
    if(z===1n||z===n-1n) continue;
    for(let i=1;i<h&&z!==n-1n;i++) z=z*z%n;
    if(z!==n-1n) return false;
  }
  return true;
}
function nextPrime(n){do{++n}while(!isPrime(n));return n;}
function checkRow(U,s,q) {
  const C=(U+s)/5, p=BigInt(U)*q+1n,x=BigInt(C)*q,m=5n*x-p;
  if(!(p<5n*x && 5n*x<=3n*p && m===BigInt(s)*q-1n)) throw Error('window');
  const cofactors=divisors(C).map(BigInt);
  const all=cofactors.concat(cofactors.map(d=>d*q));
  const mods=new Set(all.map(d=>d%m));
  for(const a of all) {
    if(x%a!==0n) throw Error('divisor');
    if(mods.has((m-a%m)%m)||mods.has((m-p*a%m)%m)) throw Error('divisible pair');
  }
  return all.length;
}
export function verify() {
  const rows=[];
  for(const t of [1,2,3,4,6,10,17,29,64,75,99,105,127,251,420,997,1024]) {
    const U=278460*t, scales=divisors(U).filter(s=>s%5===0);
    const limit=(55692n*BigInt(t)+1n)*(55692n*BigInt(t)+2n);
    const sharp=scales.reduce((m,s)=>{
      const b=BigInt(U/s+2)*BigInt((U+s)/5);return b>m?b:m;
    },0n);
    if(sharp!==limit) throw Error('extremal coefficient');
    const old=divisors(278460).filter(s=>s%5===0).map(s=>s*t);
    const qOld=nextPrime(3101765942n*BigInt(t)), qAll=nextPrime(limit);
    let oldDiv=0,allDiv=0;
    for(const s of old) oldDiv+=checkRow(U,s,qOld);
    for(const s of scales) allDiv+=checkRow(U,s,qAll);
    rows.push({t,fixed:qOld.toString(),all:qAll.toString(),fixedScales:old.length,
      allScales:scales.length,allDivisors:allDiv,fixedDivisors:oldDiv});
  }
  return {rows,totalScaleTests:rows.reduce((x,r)=>x+r.fixedScales+r.allScales,0),
    totalDivisors:rows.reduce((x,r)=>x+r.fixedDivisors+r.allDivisors,0),weightedHits:0,plainHits:0};
}

console.log(JSON.stringify(verify(),null,2));

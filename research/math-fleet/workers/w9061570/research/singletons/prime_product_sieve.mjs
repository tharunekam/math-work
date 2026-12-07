export function segmentProductDivisors(rows, from, to, blockSize=32768, groupSize=512) {
  if (!Number.isSafeInteger(from) || !Number.isSafeInteger(to) || from < 2 || to < from ||
      to > 1000000000 || !Number.isInteger(blockSize) || blockSize < 100 ||
      !Number.isInteger(groupSize) || groupSize < 2) throw Error("invalid interval");
  const chosen=rows.map(row => {
    const nom=10n*BigInt(row.C)*10n**BigInt(row.length)+1n, den=BigInt(row.F-10);
    if(nom%den!==0n) throw Error("nonintegral quotient");
    return {row, q:nom/den};
  });
  const product = xs => {
    let cur=xs;
    while(cur.length>1){
      const next=[];
      for(let i=0;i<cur.length;i+=2) next.push(i+1<cur.length?cur[i]*cur[i+1]:cur[i]);
      cur=next;
    }
    return cur[0]??1n;
  };
  const Q=product(chosen.map(x=>x.q));
  const root=Math.floor(Math.sqrt(to)), small=new Uint8Array(root+1), primes=[];
  for(let p=2;p<=root;p++) if(!small[p]){
    primes.push(p);
    for(let n=p*p;n<=root;n+=p)small[n]=1;
  }
  let primeCount=0,divisorHits=0;
  const found=[];
  for(let lo=from;lo<=to;lo+=blockSize){
    const hi=Math.min(to,lo+blockSize-1), composite=new Uint8Array(hi-lo+1);
    for(const p of primes)for(let n=Math.max(p*p,Math.ceil(lo/p)*p);n<=hi;n+=p)composite[n-lo]=1;
    const flat=[];
    for(let n=lo;n<=hi;n++) if(!composite[n-lo])flat.push(n);
    primeCount+=flat.length;
    const groups=[];
    for(let i=0;i<flat.length;i+=groupSize){
      const ends=flat.slice(i,i+groupSize);
      groups.push([ends, product(ends.map(BigInt))]);
    }
    const modulus=product(groups.map(x=>x[1])), rem=Q%modulus;
    for(const [ends,group] of groups){
      const sub=rem%group;
      for(const p of ends){
        const bp=BigInt(p); if(sub%bp!==0n)continue;
        for(const {row,q} of chosen)if(q%bp===0n){
          if(q<=bp)throw Error("not a proper divisor");
          found.push({...row,factor:p});divisorHits++;
        }
      }
    }
  }
  return {from,to,primeCount,divisorHits,found};
}

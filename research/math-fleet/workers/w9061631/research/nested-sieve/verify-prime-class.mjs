function primeBranchAudit(limit) {
  if (limit>1000000000 || limit<2) throw Error('limit outside the exact arithmetic range');
  const oddFactor = new Uint16Array(Math.floor(limit/2)+1);
  const minFactor = n => n%2 ? (oddFactor[Math.floor(n/2)] || n) : 2;
  for (let p=3; p*p<=limit; p+=2) {
    if (minFactor(p)!==p) continue;
    for(let k=p*p;k<=limit;k+=2*p) {
      const j=Math.floor(k/2);
      if(!oddFactor[j]) oddFactor[j]=p;
    }
  }
  function divisors(n) {
    const out = [1];
    while (n > 1) {
      const p = minFactor(n);
      const size = out.length;
      let power = 1;
      do {
        power *= p;
        n /= p;
        for (let i = 0; i < size; i++) out.push(out[i] * power);
      } while (n % p === 0);
    }
    return out;
  }
  const counts = [0,0];
  const maximum = [null,null];
  const histogram = [{},{}];
  const negative = [[],[]];
  const costly = [[],[]];
  let primes = 0;
  let testedOffsets = 0;
  for (let p = 2; p <= limit; p += p === 2 ? 1 : 2) {
    if (minFactor(p)!==p) continue;
    primes++;
    const hit = [null,null];
    for (let d = 5 - p % 5; d <= 2*p && !(hit[0] && hit[1]); d += 5) {
      const x = (p+d)/5;
      testedOffsets++;
      const ds = divisors(x);
      const residue = new Map();
      for (const a of ds) if (!residue.has(a%d)) residue.set(a%d,a);
      for (const b of ds) {
        if (!hit[0]) {
          const a = residue.get((d-b%d)%d);
          if (a !== undefined) hit[0] = [p,x,d,a,b];
        }
        if (!hit[1]) {
          const a = residue.get((d-(p%d)*(b%d)%d)%d);
          if (a !== undefined) hit[1] = [p,x,d,a,b];
        }
        if (hit[0] && hit[1]) break;
      }
    }
    for (let j=0;j<2;j++) {
      const tuple=hit[j];
      if (!tuple) {negative[j].push(p);continue;}
      counts[j]++;
      const [P,x,d,a,b]=tuple;
      if (P!==p || x%a || x%b || p>=5*x || 5*x>3*p ||
        (a%d+(j?p%d:1)*(b%d))%d) throw Error("invalid direct tuple "+tuple);
      histogram[j][d]=(histogram[j][d]||0)+1;
      if (maximum[j]===null || d>maximum[j][2]) maximum[j]=tuple;
      if(d>1000)costly[j].push(tuple);
    }
  }
  return {limit,primes,testedOffsets,counts,maximum,histogram,negative,costly};
}
console.log(JSON.stringify(primeBranchAudit(100000000),null,2));

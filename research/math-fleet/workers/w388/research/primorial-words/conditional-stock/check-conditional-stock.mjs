function replay() {
  const primes = [2, 3, 5, 7, 11, 13];
  const P = primes.reduce((a, p) => a * p, 1);
  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  const pop = a => a ? 1 + pop(a & (a - 1)) : 0;
  const falling = (v, r) => Array.from({length:r}, (_,i) => v-i).reduce((a,b)=>a*b,1);
  let cylinders = 0, identities = 0, laws = 0, worstTV = 0, worstExcess = -1;
  const table = [];
  for (let L = 2; L <= 10; L++) {
    const small = primes.filter(p => p <= L);
    const tail = primes.filter(p => p > L);
    const Q = small.reduce((a,p) => a*p, 1);
    const mask = (a, mod) => {
      let m = 0;
      for (let j = 0; j <= L; j++) if (gcd(a+j,mod) === 1) m |= 1<<j;
      return m;
    };
    const stock = Array.from({length:Q},(_,a)=>mask(a,Q));
    const counts = new Map();
    const stride = 1<<(L+1);
    for (let t = 0; t < P; t++) {
      const final = mask(t,P);
      const a = t % Q;
      for (let d = final;; d = (d-1)&final) {
        const key = a*stride+d;
        const n = pop(stock[a])-pop(d);
        const h = counts.get(key) || Array(n+1).fill(0);
        h[pop(final)-pop(d)]++;
        counts.set(key,h);
        if (d === 0) break;
      }
    }
    let possible=0;
    for (let a=0;a<Q;a++) possible += 2**pop(stock[a]);
    if (counts.size !== possible) throw Error('Missing positive conditional cylinder');
    for (const [key,h] of counts) {
      const d = key%stride, k = pop(d), n = h.length-1;
      cylinders++;
      for (let r=0;r<=n;r++) {
        const direct = h.reduce((a,c,i)=>a+c*(i<r?0:falling(i,r)),0);
        const product = falling(n,r)*tail.reduce((a,p)=>a*(p-k-r),1);
        if (direct !== product) throw Error(JSON.stringify({L,key,r,direct,product}));
        identities++;
      }
      if (n === 0) continue;
      const sum = h.reduce((a,z)=>a+z,0);
      const A = tail.reduce((a,p)=>a*(1-1/(p-k)),1);
      const mean = n*A;
      if (!mean) continue;
      const second = n<2 ? 0 : tail.reduce((a,p)=>a*(1-2/(p-k)),1);
      const variance = n*A*(1-A)+n*(n-1)*(second-A*A);
      const bound = (1-Math.exp(-mean))*(1-variance/mean);
      let probability = Math.exp(-mean), positive=0;
      for (let i=0;i<=n;i++) {
        positive += Math.max(0,h[i]/sum-probability);
        probability *= mean/(i+1);
      }
      if (positive > bound+1e-11) throw Error(JSON.stringify({L,key,positive,bound}));
      laws++; worstTV=Math.max(worstTV,positive);
      worstExcess=Math.max(worstExcess,positive-bound);
    }
    table.push({L,early_modulus:Q,tail_factors:tail,compatible_cylinders:counts.size});
  }
  return {primorial:P,all_translations_per_width:P,widths:table,compatible_cylinders:cylinders,
    exact_integer_factorial_identities:identities,nonzero_laws_tested:laws,
    maximum_observed_total_variation:worstTV,maximum_observed_difference_from_bound:worstExcess};
}
console.log(JSON.stringify(replay(), null, 2));

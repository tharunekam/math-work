// Replay the registered empirical Fin/subset cube and its genuine scalar selector.
const tuples = (p, n) => {
  let a = [[]];
  for (let k = 0; k < n; k++) a = a.flatMap(t => Array.from({length: p}, (_, h) => [...t, h]));
  return a;
};
const sums = (p, h) => {
  let z = [0];
  for (const v of h) z = [...z, ...z.map(x => (x + v) % p)];
  return z;
};
const product = (a, x, v) => v.reduce((u, t) => u * a[(x + t) % a.length], 1);
const registeredOrders = {4:0,5:0,6:0,7:0};
let cases = 0, rawCubes = 0, originalMarks = 0, checkMoments = 0, testedDirections = 0, directFourierTerms = 0, maxAbsError = 0;
for (const p of [5, 7, 11]) for (let M = 2; M <= (p-1)/2; M++) {
  const waves = Array.from({length: p}, (_, u) => Array.from({length: p}, (_, x) => {
    const angle = -2 * Math.PI * ((u*x) % p) / p;
    return [Math.cos(angle), Math.sin(angle)];
  }));
  for (let mask = 1; mask < 2**M - 1; mask++) for (const n of [0,1,2,3]) {
    if (n >= 2 && p > 7) continue;
    const red = Array.from({length: M}, (_, i) => (mask >>> i) & 1);
    const density = red.reduce((a,b) => a+b,0) / M;
    const F = Array.from({length: p}, (_, x) => 1<=x && x<=M ? red[x-1]-density : 0);
    const rawDirections = tuples(p, n+2), original = tuples(p, n);
    let raw = 0;
    for (const h of rawDirections) {
      const v = sums(p,h);
      for (let x=0;x<p;x++) raw += product(F,x,v);
    }
    rawCubes += p*rawDirections.length;
    const actual = raw / (p*rawDirections.length);
    let fourth = 0;
    const rows = [];
    for (const t of original) {
      const v = sums(p,t);
      const differences = F.map((_,x) => product(F,x,v));
      const scores = waves.map(w => {
        let a=0,b=0;
        for (let x=0;x<p;x++) { a += differences[x]*w[x][0]; b += differences[x]*w[x][1]; }
        return (a*a + b*b)/(p*p);
      });
      fourth += scores.reduce((s,u)=>s+u*u,0);
      rows.push(scores);
      directFourierTerms += p*p;
    }
    fourth /= original.length;
    maxAbsError = Math.max(maxAbsError,Math.abs(actual-fourth));
    if (Math.abs(actual-fourth)>2e-12 || actual<=0) throw Error('actual cube fourth moment');
    const alpha = actual*0.75;
    for (const k of [4,5,6,7]) {
      const order = Math.max(2, k%2===1 ? k-2 : k-1);
      if (n+2 !== order || p > 4*M) continue;
      if (Math.log(alpha) < 2**order*Math.log(1/(4096*(k+1)**3*2**k))) throw Error('empirical threshold');
      registeredOrders[k]++;
    }
    const heavy = rows.filter(r=>Math.max(...r)>=alpha/2);
    if (heavy.length+1e-12 < alpha/2*original.length) throw Error('true selector density');
    originalMarks += heavy.length;
    checkMoments++;
    testedDirections += original.length;
    cases++;
  }
}
const receipt={cases,registeredOrders,rawCubes,originalMarks,checkedFourierMoments:checkMoments,testedDirections,directFourierTerms,maxAbsError};
console.log(JSON.stringify(receipt,null,2));

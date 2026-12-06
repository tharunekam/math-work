function fibrePeaks({p: decimal, D}, firstDigit) {
  const p = BigInt(decimal);
  const base = firstDigit ? 30 : 6, countPerIndex = firstDigit ? 125 : 625;
  const fib = [0n, 1n];
  for (let k = 2; k <= D + 1; k++) fib.push((fib[k-2] + fib[k-1]) % p);
  const returns = k => fib[k] === 0n && fib[k+1] === 1n;
  if (!returns(D) || [2,3,5].some(q => D % q === 0 && returns(D/q))) throw Error("wrong period " + p);
  function orbits(square) {
    const ids = [], tables = [], keys = new Map();
    for (let a = 0; a < base; a++) {
      const freq = new Map();
      for (let i = 0; i < countPerIndex; i++) {
        let x = fib[(2*a + 2*base*i) % D];
        if (square) x = x*x % p;
        freq.set(x, 1 + (freq.get(x) || 0));
      }
      const pairs = [...freq].sort(([x],[y]) => x<y ? -1 : x>y ? 1 : 0);
      const key = pairs.map(([x,m]) => x+"x"+m).join(",");
      if (!keys.has(key)) { keys.set(key,tables.length); tables.push(pairs); }
      ids.push(keys.get(key));
    }
    return {ids,tables};
  }
  const ordinary = orbits(false), squares = orbits(true);
  const peaks = ordinary.tables.map(xs => squares.tables.map(ys => {
    const count = new Map();
    let best = 0;
    for (const [x,m] of xs) for (const [y,k] of ys) {
      let z = x+y;
      if (z >= p) z -= p;
      const t = (count.get(z) || 0) + m*k;
      count.set(z,t);
      if (t>best) best=t;
    }
    return best;
  }));
  return {p:decimal,D,ordinary:ordinary.ids,squares:squares.ids,peaks,maximum:Math.max(...peaks.flat())};
}
import fs from "node:fs";
const inputs=JSON.parse(fs.readFileSync(process.argv[2]));
const rows=[];
for (const x of inputs) {
  const conditional=fibrePeaks(x,true), absolute=fibrePeaks(x,false);
  rows.push({p:x.p,D:x.D,conditional,absolute});
  process.stderr.write(x.D+" "+x.p.length+" "+conditional.maximum+" "+absolute.maximum+"\n");
}
console.log(JSON.stringify(rows));

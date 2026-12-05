function fieldTables(degree) {
  const size = 2 ** degree;
  for (let low = 3; low < size; low += 2) {
    const poly = size + low, values = [];
    let x = 1;
    do {
      values.push(x);
      x <<= 1;
      if (x & size) x ^= poly;
    } while (x !== 1);
    if (values.length === size - 1) return [values, new Map(values.map((v,i) => [v,i]))];
  }
  throw Error('No primitive polynomial');
}

function verify(s) {
  const q = 2 ** s, mod = q ** 3 - 1, step = mod / (q - 1);
  const [exp, log] = fieldTables(3*s);
  const add = (a,b) => (a + b) % mod, sub = (a,b) => (a - b + mod) % mod;
  const demand = (b) => { if (!b) throw Error('Verification failure, q=' + q); };
  const base = [0, ...Array.from({length:q-1}, (_,i) => exp[i*step])];
  const theta = exp[1], trace = theta ^ exp[q] ^ exp[q*q % mod];
  demand(base.includes(trace));
  const row = base.map(u => log.get(theta ^ u));
  const sites = new Set(), differences = new Set(), doubles = new Set();
  for (const a of row) {
    doubles.add(add(a,a));
    for (const b of row) { sites.add(add(a,b)); differences.add(sub(a,b)); }
  }
  demand(sites.size === q*(q+1)/2);
  const scores = new Int32Array(mod);
  for (const a of sites) for (const b of sites) scores[sub(a,b)]++;
  const special = new Set(base.slice(1).map(v => sub(log.get(v),log.get(theta ^ trace ^ v))));
  const exceptional = new Set([...special,...[...special].map(h => sub(0,h))]);
  demand(exceptional.size === 2*(q-1));
  for (const h of special) for (const x of sites) if (sites.has(sub(x,h))) demand(doubles.has(x));
  let maximum = 0;
  for (let h = 0; h < mod; h++) {
    const r = scores[h];
    if (!h) demand(r === sites.size);
    else if (!(h % step)) demand(!r);
    else if (differences.has(h)) demand(r === q);
    else if (exceptional.has(h)) demand(r === q/2);
    else {
      demand(Math.max(0, Math.abs(4*r-q)-14) ** 2 <= 4*q);
      maximum = Math.max(maximum, r);
    }
  }
  return [q,mod,exceptional.size,maximum];
}
const results = [];
for (let s=1; s<=5; s++) results.push(verify(s));

console.log('q, shifts, exceptional shifts, maximum separable off-difference count');
for (const row of results) console.log(row.join(' '));

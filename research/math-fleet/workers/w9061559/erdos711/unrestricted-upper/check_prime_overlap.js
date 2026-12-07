"use strict";

function gcd(a, b) {
  while (b) [a, b] = [b, a % b];
  return a;
}

function factors(n) {
  const divisors = [];
  for (let j = 1; j*j <= n; ++j) {
    if (n % j !== 0) continue;
    divisors.push(j);
    if (j*j !== n) divisors.push(n/j);
  }
  return divisors;
}

function verify(steps, length, variant) {
  const r = steps.length, X = Math.max(...steps), cut = 4*length;
  const H = X*length;
  if (new Set(steps).size !== r || 2*Math.min(...steps) <= X) throw Error("invalid band");
  const count = new Map();
  for (const e of steps) for (const b of factors(e)) count.set(b, 1 + (count.get(b) || 0));
  const lambda = Math.max(1, ...Array.from(count, ([b,c]) => b === 1 ? 0 : c));
  let squares = 0n, divisorBound = BigInt(r*r);
  for (const e of steps) {
    for (const f of steps) if (e !== f) squares += BigInt(gcd(e,f))**2n;
    for (const b of factors(e)) if (b > 1) divisorBound += BigInt(b)**2n*BigInt(count.get(b)-1);
  }
  if (squares > divisorBound || divisorBound > BigInt(r*r) + 2n*BigInt(lambda-1)*BigInt(r)*BigInt(X)**2n)
    throw Error("gcd-square majorant");

  let common = 1n;
  for (let b=2; b<=cut; ++b) common = common*BigInt(b/gcd(b, Number(common % BigInt(b))));
  let endpoints = 0n, inverted = 0n, endpointBound = BigInt(r*r)*common;
  for (const e of steps) for (const b of factors(e)) if (b <= cut)
    for (const f of steps) endpoints += BigInt(gcd(b,f))*(common/BigInt(b));
  for (let b=1; b<=cut; ++b) {
    let terms = 0;
    for (const g of factors(b)) {
      let phi = 0;
      for (let a=1; a<=g; ++a) if (gcd(a,g) === 1) ++phi;
      terms += phi*(count.get(g) || 0);
    }
    inverted += BigInt((count.get(b)||0)*terms)*(common/BigInt(b));
    if (b>1) endpointBound += BigInt(lambda*r)*(common/BigInt(b)) + BigInt(lambda*lambda)*common;
  }
  if (endpoints !== inverted || endpoints > endpointBound) throw Error("truncated divisor sum");
  const rows = steps.map((e,i) => {
    const offset = variant === 0 ? 0 : (i*i*103 + 7*i + 11) % H;
    return new Set(Array.from({length}, (_,j) => offset + e*j));
  });
  let repeated = 0, nontrivial = 0;
  for (let i=0;i<r;++i) for (let j=0;j<r;++j) if (i !== j) {
    const t = [...rows[i]].filter(x => rows[j].has(x)).length;
    repeated += t*(t-1);
    if (t>1) ++nontrivial;
  }
  if (BigInt(repeated)*BigInt(X)**2n > 128n*BigInt(length)**2n*squares) throw Error("actual intersections");
  return {steps:r, max_step:X, length, variant, prime_multiplicity:lambda,
    gcd_square_sum:String(squares), endpoint_equal:true, repeated_intersections:repeated,
    ordered_row_pairs_with_two_sites:nontrivial};
}

function main() {
  const families = [
    Array.from({length:20},(_,i)=>21+i),
    [101,103,107,109,113,127,131,137,139],
    [101,103,107,109].flatMap(p=>[17,19,23].map(q=>p*q)),
    [1009*47,1009*53,1013*59,1013*61,1019*67,1019*71,1021*73,1021*79],
    [120,126,132,140,150,154,156,165,168,175,180,182,187],
  ];
  const cases=[];
  for (const D of families) for (const length of [4,8,12,24])
    for (const variant of [0,1]) cases.push(verify(D,length,variant));
  return {cases:cases.length, exact_endpoint_inversions:cases.length, rows:cases};
}

if (require.main === module) process.stdout.write(JSON.stringify(main(), null, 2)+"\n");
module.exports = {main};

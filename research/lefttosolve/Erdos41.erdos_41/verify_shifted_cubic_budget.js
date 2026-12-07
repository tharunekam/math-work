'use strict';

// Independent ordered-pair replay of the integer offset certificate.
const N = 1200, dilation = 1048576n, cap = 10n**16n;
const numRanks = BigInt(N);
const charges = Array.from({length: N}, (_, t) => {
  const i = BigInt(t+1);
  const value = cap * 8n * (numRanks-i)**4n / (i*numRanks**4n);
  return value < cap ? value : cap;
});

function integerSquareRoot(value) {
  if (value < 2n) return value;
  let x = 1n << BigInt(Math.ceil(value.toString(2).length / 2));
  while (true) {
    const next = (x + value/x) >> 1n;
    if (next >= x) return x;
    x = next;
  }
}

const caps = Array.from({length: N}, (_, t) => (t+2)**3);
const endpoints = [1];
const limit = 2*caps[N-1]+1;
while (endpoints.at(-1) < limit) {
  const x = endpoints.at(-1);
  endpoints.push(x + Math.ceil(x/2048));
}

function firstAtLeast(x) {
  let lo = 0, hi = endpoints.length-1;
  while (lo < hi) {
    const mid = Math.floor((lo+hi)/2);
    if (endpoints[mid] >= x) hi = mid;
    else lo = mid+1;
  }
  return lo;
}

const mass = Array(endpoints.length).fill(0n);
let Z = 0n, R = 0n;
for (let i = 0; i < N; i++) {
  let rowNorm = 0n;
  for (let j = 0; j < N; j++) {
    const weight = integerSquareRoot((charges[i]+charges[j])/2n);
    mass[firstAtLeast(caps[i]+caps[j]+1)] += weight;
    rowNorm += weight*weight;
  }
  Z += rowNorm;
  if (rowNorm > R) R = rowNorm;
}

// Construct the least concave majorant of the cumulative mass at the
// physical endpoints. Equal consecutive slopes may be left in place.
const hull = [{x:0n, y:0n}];
let accumulated = 0n;
for (let i = 0; i < endpoints.length; i++) {
  accumulated += mass[i];
  const point = {x:BigInt(endpoints[i]), y:accumulated};
  while (hull.length >= 2) {
    const a = hull.at(-2), b = hull.at(-1);
    if ((b.y-a.y)*(point.x-b.x) >= (point.y-b.y)*(b.x-a.x)) break;
    hull.pop();
  }
  hull.push(point);
}

let lower = 0n;
for (let i = 1; i < hull.length; i++) {
  const a = hull[i-1], b = hull[i];
  lower += (b.y-a.y)**2n/(b.x-a.x);
}
const L = charges.reduce((a,b) => a+b,0n);
const X = 4n*R > 2n*L ? 4n*R-2n*L : 0n;
const upperDen = dilation**2n*(dilation-1n);
const upperNum = 2n*L*upperDen + 2n*Z*(dilation-1n) + 36n*X*dilation**2n;
if (lower*upperDen <= upperNum) throw Error('Missing strict energy separation');
if (lower !== 625013801941751914n || upperNum !== 718709400869756078016353606092971150n)
  throw Error('Integer comparison differs from the independent grouped calculation');
console.log(JSON.stringify({n:N,dilation,orderedPairs:N*N,pools:hull.length-1,mass:accumulated,
  L,R,Z,lower,upperNum,upperDen,marginPPM:(lower*upperDen-upperNum)*1000000n/upperNum},
  (_,v) => typeof v === 'bigint' ? String(v) : v,2));

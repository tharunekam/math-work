// Exact verification for the twin-path construction on the middle target range.
import { readFileSync } from "node:fs";

function readJson(name) {
  return JSON.parse(readFileSync(new URL(name, import.meta.url), "utf8"));
}

function requireTrue(ok, subject) {
  if (!ok) throw new Error(subject);
}

const triangle = n => n * (n - 1) / 2;
const ceilDiv = (n, d) => Math.floor((n + d - 1) / d);

function firstOrder(value) {
  let n = Math.floor((1 + Math.sqrt(1 + 8 * value)) / 2);
  while (triangle(n) < value) n++;
  while (triangle(n - 1) >= value) n--;
  requireTrue(triangle(n - 1) < value && value <= triangle(n), "triangular inverse");
  return n;
}

function parameters(m) {
  const k = firstOrder(m + 1);
  const d = triangle(k) - m;
  const h = d % 2 === 1 ? 4 : 5;
  const s = Math.floor((k - 2) / (d + 1));
  const ratio = m >= 27591 ? 60 : 40;
  const r = Math.floor((k + d + h + 1) / 2);
  const q0 = Math.floor(firstOrder(ratio * m - 4) / 4);
  return {m, k, d, h, s, ratio, r, q0, size: k + 1};
}

// Fractions need no reduction for these bounded-depth comparisons.
const frac = (n, d = 1n) => [BigInt(n), BigInt(d)];
const plus = ([a,b], [c,d]) => [a*d+b*c,b*d];
const times = ([a,b], [c,d]) => [a*c,b*d];
const divide = ([a,b], [c,d]) => [a*d,b*c];
const less = ([a,b], [c,d]) => a*d < b*c;
const square = ([a,b]) => [a*a,b*b];

function collisionBound({q0,s}, reserve) {
  const u = plus(frac(2,s), frac(reserve+1,q0));
  const m0 = plus(times(plus(frac(4),frac(2,s)),frac(q0)), frac(reserve));
  const relative = divide(plus(frac(12),times(frac(8),u)),plus(frac(4),u));
  const correction = divide(m0,plus(m0,frac(-1)));
  return times(times(frac(2),square(relative)),correction);
}

// Positive dyadics retain at most 128 significant bits. Every truncation rounds up.
function roundUp(n, e) {
  const drop = Math.max(0, n.toString(2).length - 128);
  return [(n + (1n << BigInt(drop)) - 1n) >> BigInt(drop), e + drop];
}

function upper([n,d]) {
  requireTrue(n > 0n && d > 0n, "positive rational base");
  const shift = Math.max(0, 128 + d.toString(2).length - n.toString(2).length);
  return roundUp(((n << BigInt(shift)) + d - 1n) / d, -shift);
}

function multiply([a,b], [c,d]) {
  return roundUp(a*c, b+d);
}

function power(base, n) {
  let out = [1n,0];
  while (n > 0) {
    if (n % 2 === 1) out = multiply(out,base);
    base = multiply(base,base);
    n = Math.floor(n/2);
  }
  return out;
}

function below([a,e], n) {
  return e < 0 ? a < (n << BigInt(-e)) : (a << BigInt(e)) < n;
}

function binomial(n,k) {
  if (k < 0 || k > n) return 0n;
  let out = 1n;
  for (let i = 1; i <= Math.min(k,n-k); i++) {
    out = out * BigInt(n+1-i) / BigInt(i);
  }
  return out;
}

function verifyTail(job, cut, reserve, xNumerator, yDenominator) {
  const {m,k,d,h,s,r,q0,size} = job;
  requireTrue(s >= 3 && ceilDiv(k-1,s) >= d+2, "path size " + m);
  requireTrue(q0 <= cut && (s-2)*q0 >= (reserve+1)*s, "mixed slot degrees " + m);
  requireTrue(m-4 > triangle(k-1) && (triangle(k)-m+h)%2 === 1, "attachment shift");
  requireTrue(triangle(size)-2*(r-1) > m-h, "protected palette");
  requireTrue(less(collisionBound(job,reserve),frac(reserve-3)), "collision allowance " + m);
  const z4 = frac((20n+BigInt(xNumerator))**4n-20n**4n,20n**4n*BigInt(yDenominator));
  const z5 = frac((20n+BigInt(xNumerator))**5n-20n**5n,20n**5n*BigInt(yDenominator));
  const w4 = plus(frac(1),z4), w5 = plus(frac(1),z5);
  const deriv4 = times(frac(s-2,s),divide(square(z4),w4));
  const deriv5 = times(frac(2,s),divide(square(z5),w5));
  const left = plus(frac(size),times(frac(2*cut),plus(deriv4,deriv5)));
  const continuous = times(plus(frac(4),frac(2,s)),frac(cut));
  const right = times(frac(3*r),divide(continuous,plus(continuous,frac(reserve))));
  requireTrue(less(left,right), "decreasing tail " + m);
  const b = ceilDiv(2*cut,s)+reserve;
  let num = power(upper(w4),4*cut);
  num = multiply(num,power(upper(divide(w5,w4)),4*(b+1)));
  num = multiply(num,power(upper(frac(yDenominator)),size));
  num = multiply(num,power(upper(frac(20,xNumerator)),4*r));
  const denominator = binomial(4*cut+Math.floor(2*cut/s)+reserve,r)**3n;
  requireTrue(below(num,denominator),"occupation tail " + m);
}

// The finite occupancy sums repeatedly query low binomial coefficients.
const rows = [[1n]];
function pascal(n) {
  while (rows.length <= n) {
    const last = rows.at(-1), next = [1n];
    for (let i=1; i<=Math.min(215,rows.length); i++) next.push((last[i]??0n)+last[i-1]);
    rows.push(next);
  }
  return rows[n];
}

function choose(n,k) {
  if (k < 0 || k > n) return 0n;
  return n<1100 && k<=215 ? pascal(n)[k] : binomial(n,k);
}

function exactDensity(q,b,r,size) {
  const least = ceilDiv(r,5);
  const occupied = Array(r+1).fill(0n);
  for (let j=least; j<=r; j++) {
    let count = 0n;
    for (let i=Math.max(0,j-q+b,r-4*j); i<=Math.min(b,j); i++) {
      count += choose(q-b,j-i)*choose(b,i)*choose(4*j+i,r);
    }
    for (let t=least; t<j; t++) count -= occupied[t]*choose(q-t,j-t);
    requireTrue(count>=0n,"negative exact occupancy");
    occupied[j] = count;
  }
  const mass = choose(4*q+b,r);
  requireTrue(occupied.reduce((x,y)=>x+y,0n)===mass, "one-role mass");
  const pairs = Array(2*r+1).fill(0n);
  for (let i=least; i<=r; i++) {
    for (let j=least; j<=r; j++) pairs[i+j] += occupied[i]*occupied[j];
  }
  let prefix = 0n;
  const cumulative = pairs.map(y => prefix += y);
  let dense = 0n;
  for (let i=0; i<=Math.min(size,2*r); i++) dense += pairs[i]*cumulative[Math.min(2*r,size-i)];
  return [dense,mass**3n];
}

function capacity(q,b,r,size) {
  const M = 4*q+b;
  requireTrue(0 <= b && b <= q && 0 < r && r <= M, "finite sample dimensions");
  const h = BigInt(M*(M-1)), a = BigInt(12*q+8*b);
  const conflict = [(2n*a*h-a*a)**2n,2n*h**3n];
  const [n,d] = plus(conflict,exactDensity(q,b,r,size));
  const lost = n/d;
  return lost >= BigInt(M) ? 0 : M-Number(lost);
}

function finiteCheck(job,cut,reserve,remaining) {
  const {m,s,h,ratio,r,size,q0} = job;
  if (q0 === cut) return [0,0,0];
  const demands = new Map();
  for (let L=4*q0-3; L<4*cut; L++) {
    for (let delta=1; delta<ceilDiv(L,s); delta++) {
      const c = triangle(L+1)+1-delta;
      if (c <= ratio*m || (c-m)%3 !== 0) continue;
      let n = L+1;
      while ((triangle(n)+h-c)%2 !== 0) n++;
      const q = Math.floor(n/4), e=(triangle(n)+h-c)/2;
      if (q>=cut) continue;
      requireTrue(q>=q0 && e>=0 && n<=L+3,"finite-order bracket");
      if (!demands.has(q)) demands.set(q,[]);
      demands.get(q).push([c,e]);
    }
  }
  let samples=0, pairs=0;
  for (const [q,needed] of demands) {
    const most = Math.max(...needed.map(row=>row[1]));
    let best=0;
    for (let b=ceilDiv(2*q,s)+reserve; b>=0 && 4*q+b>best && best<most; b--) {
      best=Math.max(best,capacity(q,b,r,size));
      samples++;
    }
    for (const [c,e] of needed) {
      if (e>best) remaining.push([m,c]);
    }
    pairs += needed.length;
  }
  return [demands.size,samples,pairs];
}
function run(orders, plan, expectedPairs, witnesses) {
  const orderRows = new Map(orders.map(([k,r])=>[k,r]));
  requireTrue(orderRows.size===96,"intermediate order list");
  const cases = new Map(plan.map(row=>[row[0],row]));
  requireTrue(cases.size===plan.length,"duplicate plan row");
  const obtained = [];
  const totals = {uniform:0, middle:0, offsets:0, analytic:0, finiteTargets:0, finiteOrders:0, samples:0, finitePairs:0};
  for (let m=14303; m<=64879; m++) {
    const k=firstOrder(m+1);
    if (k%2===0 || k%3===0) {totals.uniform++; continue;}
    const r0=orderRows.get(k);
    requireTrue(Number.isInteger(r0),"missing intermediate order");
    if (m<=triangle(k+1)-2*(r0-1)+1) {totals.middle++; continue;}
    if (triangle(k)-m<=12) {totals.offsets++; continue;}
    const row=cases.get(m);
    requireTrue(row && row.length===5,"absent plan row " + m);
    const [,cut,reserve,xNumerator,yDenominator]=row, job=parameters(m);
    requireTrue(row.every(Number.isSafeInteger) && reserve>=4 && xNumerator>0 && yDenominator>1,"integer plan");
    verifyTail(job,cut,reserve,xNumerator,yDenominator);
    const [ordersChecked,samples,pairs]=finiteCheck(job,cut,reserve,obtained);
    totals.analytic++;
    if (cut>job.q0) totals.finiteTargets++;
    totals.finiteOrders+=ordersChecked;
    totals.samples+=samples;
    totals.finitePairs+=pairs;
  }
  requireTrue(totals.analytic === plan.length,"extraneous plan row");
  obtained.sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  requireTrue(new Set(obtained.map(p=>p.join(","))).size===obtained.length,"duplicate residual");
  requireTrue(JSON.stringify(obtained)===JSON.stringify(expectedPairs),"residual set mismatch");
  const keys=witnesses.map(v=>v.slice(0,2)).sort((a,b)=>a[0]-b[0] || a[1]-b[1]);
  requireTrue(JSON.stringify(obtained)===JSON.stringify(keys),"affine witness coverage mismatch");
  return {...totals,remainingPairs:obtained.length,remainingTargets:new Set(obtained.map(p=>p[0])).size};
}

console.log(JSON.stringify(run(
  readJson("../middle-order-intervals-20261208/orders.json"),
  readJson("plan.json"), readJson("residuals.json"),
  readJson("../middle-affine-witnesses-20261208/affine-witnesses.json")
)));

"use strict";

// Node.js, no dependencies. The ordered asymptotic has 36 orders per simple pair.
function primeDivisors(n) {
  const factors = [];
  for (let d = 2; d*d <= n; d++) {
    if (n % d) continue;
    factors.push(d);
    while (n % d === 0) n /= d;
  }
  if (n > 1) factors.push(n);
  return factors;
}

function boseMarks(q) {
  const M = q**3-1;
  const mod = x => (x % q + q) % q;
  let cubic;
  for (let a = 1; a < q && !cubic; a++) {
    for (let b = 1; b < q; b++) {
      let root = false;
      for (let x = 0; x < q; x++) if (mod(x**3+a*x+b) === 0) root = true;
      if (!root) { cubic = [a,b]; break; }
    }
  }
  const [a,b] = cubic;
  function mul([u,v,w], [r,s,t]) {
    const d3 = v*t+w*s, d4 = w*t;
    return [mod(u*r-b*d3), mod(u*s+v*r-a*d3-b*d4), mod(u*t+v*s+w*r-a*d4)];
  }
  function power(x,n) {
    let y = [1,0,0];
    while (n > 0) {
      if (n % 2 === 1) y = mul(y,x);
      x = mul(x,x);
      n = Math.floor(n/2);
    }
    return y;
  }
  const factors = primeDivisors(M);
  let g;
  for (let i = 1; i <= M; i++) {
    const candidate = [Math.floor(i/q**2), Math.floor(i/q)%q, i%q];
    if (factors.every(p => power(candidate,M/p).join(",") !== "1,0,0")) {
      g=candidate; break;
    }
  }
  const A = [];
  let value = [1,0,0];
  for (let i=0; i<M; i++) {
    if (value[1] === 1 && value[2] === 0) A.push(i);
    value=mul(value,g);
  }
  if (A.length !== q || value.join(",") !== "1,0,0") throw Error("Invalid generator");
  const sums = new Set();
  for (let i=0; i<q; i++) for (let j=i; j<q; j++) for (let k=j; k<q; k++) {
    const t=(A[i]+A[j]+A[k])%M;
    if (sums.has(t)) throw Error("Cyclic triple-sum collision");
    sums.add(t);
  }
  return A;
}

function countAt(q) {
  const A=boseMarks(q), B=A.map(a => Math.floor((q-1)*a/q));
  const bySum=new Map();
  for (let i=0; i<q; i++) for (let j=i+1; j<q; j++) for (let k=j+1; k<q; k++) {
    const images=[B[i],B[j],B[k]];
    bySum.set(A[i]+A[j]+A[k],{images,sum:images[0]+images[1]+images[2]});
  }
  let pairs=0;
  for (const [t,u] of bySum) {
    const v=bySum.get(t+1);
    if (v && u.sum===v.sum && new Set([...u.images,...v.images]).size===6) pairs++;
  }
  if (q<=11) {
    let brute=0;
    for (const [t,u] of bySum) for (const [s,v] of bySum) {
      if (s-t===1 && u.sum===v.sum && new Set([...u.images,...v.images]).size===6) brute++;
    }
    if (brute!==pairs) throw Error("Pair comparison mismatch");
  }
  return {q, consecutivePairs:pairs, orderedPairs:36*pairs, normalizer:q**3};
}

function verify() {
  return [7,11,19,31,43,61,97].map(countAt);
}

if (typeof module !== "undefined" && require.main===module) console.table(verify());

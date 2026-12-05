"use strict";

// Run with node rotation-obstruction.js. All tests use integers.
const N = 36;
function check(condition) {
  if (!condition) throw new Error("certificate failed");
}
function gcd(a, b) { return b ? gcd(b, a % b) : a; }

// Uniform in every real slope and intercept. Between adjacent Farey
// fractions of order J, the intercept breakpoints never change order.
// For fixed slope, increasing the intercept through a breakpoint changes
// the relevant coefficient at the breakpoint itself (right continuity).
function rotationWords(J) {
  const fractions = [];
  for (let d = 1; d <= J; ++d) for (let n = 0; n <= d; ++n)
    if (gcd(n, d) === 1) fractions.push([n, d]);
  fractions.sort(([a,b],[c,d]) => a*d-b*c);
  const words = new Set();
  for (let i = 1; i < fractions.length; ++i) {
    const [a,b] = fractions[i-1], [c,d] = fractions[i];
    const p = a+c, q = b+d;
    // The mediant p/q is strictly between the endpoints.
    const intercepts = new Set([0]);
    for (let j = 1; j <= J; ++j) intercepts.add((q - j*p % q) % q);
    for (const t of intercepts) for (const geometric of [0,1]) {
      let w = "";
      for (let j = 1; j <= J; ++j) {
        const f = Math.floor((j*p+t)/q) + geometric*j;
        w += f % 2 ? "-" : "+";
      }
      words.add(w);
    }
  }
  return words;
}

function trie(words) {
  const children = [[-1],[-1]];
  for (const word of words) {
    let vertex = 0;
    for (const c of word) {
      const pair = children[c === "+" ? 0 : 1];
      if (pair[vertex] < 0) {
        pair[vertex] = children[0].length;
        children[0].push(-1);
        children[1].push(-1);
      }
      vertex = pair[vertex];
    }
  }
  return children;
}

const tries = [null], pos = Array(10).fill(0);
const signs = Array.from({length:10}, () => new Int8Array(N+1));
const partial = Array.from({length:10}, () => new Int32Array(N+1));
partial.forEach(row => row[0] = 1);
for (let k = 1; k <= 9; ++k) tries.push(trie(rotationWords(Math.floor(N/k))));
const valid = Array(N+1).fill(0);
const last = [];
function visit(m) {
  ++valid[m-1];
  if (m === N) {
    last.push(signs.slice(1).map((row,h) => Array.from(
      row.slice(1, 1+Math.floor((m-1)/(h+1))), v => v===1?"+":"-").join("")));
  }
  if (m>N) return;
  const rows = [], drift = Array(10).fill(0);
  let base = 0;
  for (let k = 1; k<=9; ++k) {
    if (m % k === 0) rows.push(k);
    for (let e=k, j=1; e<m; e+=k, ++j)
      drift[k] += signs[k][j] * partial[k-1][m-e];
    base += drift[k];
  }
  function choose(i,s) {
    if (Math.abs(base+s)>1+rows.length-i) return;
    if (i===rows.length) {
      partial[0][m]=0;
      for (let k=1; k<=9; ++k)
        partial[k][m]=partial[k-1][m]+drift[k]+(m%k===0 ? signs[k][m/k] : 0);
      visit(m+1);
      return;
    }
    const k=rows[i], previous=pos[k];
    for (let op=0; op<2; ++op) {
      if (m===1 && op===1) continue; // Substitute X -> -X.
      const next=tries[k][op][previous];
      if (next<0) continue;
      pos[k]=next;
      signs[k][m/k]=op===0 ? 1 : -1;
      choose(i+1,s+signs[k][m/k]);
    }
    pos[k]=previous;
  }
  choose(0,0);
}
visit(1);
check(valid[35]===8 && valid[36]===0);
for (const words of last) {
  let product=Array(36).fill(0);
  product[0]=1;
  words.forEach((word,h) => {
    const row=product.slice(), k=h+1;
    for (let j=1;j<=word.length;++j) {
      const sign=word[j-1]==="+"?1:-1;
      for (let m=k*j;m<36;++m) row[m]+=sign*product[m-k*j];
    }
    product=row;
  });
  check(product.every(c=>Math.abs(c)<=1));
}
console.log(JSON.stringify({valid, total:valid.reduce((a,b)=>a+b,0), witness35:last[0]}));

"use strict";

function multiply(a, b, q) {
  const modulus = q === 4 ? 7 : 11;
  let c = 0;
  while (b) {
    if (b & 1) c ^= a;
    b >>= 1;
    a <<= 1;
    if (a & q) a ^= modulus;
  }
  return c;
}

function rank(A, q) {
  const rows = A.map(row => row.slice());
  let s = 0;
  for (let j = 0; j < (rows[0]?.length || 0); ++j) {
    let p = s;
    while (p < rows.length && !rows[p][j]) ++p;
    if (p === rows.length) continue;
    [rows[p], rows[s]] = [rows[s], rows[p]];
    const pivot = rows[s][j];
    for (let i = s + 1; i < rows.length; ++i) {
      const z = rows[i][j];
      if (!z) continue;
      for (let h = j; h < rows[s].length; ++h)
        rows[i][h] = multiply(rows[i][h], pivot, q) ^ multiply(rows[s][h], z, q);
    }
    ++s;
  }
  return s;
}

function auditField(q, n, symmetric) {
  const entries = [];
  for (let i = 0; i < n; ++i)
    for (let j = 0; j < n; ++j)
      if (i !== j && (!symmetric || i < j)) entries.push([i,j]);
  let count = 0, equalityWithExceptional = 0;
  for (let mask = 0; mask < 2 ** entries.length; ++mask) {
    const A = Array.from({length:n}, () => Array(n).fill(0));
    entries.forEach(([i,j],h) => {
      A[i][j] = (mask >> h) & 1;
      if (symmetric) A[j][i] = A[i][j];
    });
    for (let diagonal = 0; diagonal < q ** n; ++diagonal) {
      let code = diagonal;
      const fixed = [];
      for (let i = 0; i < n; ++i) {
        A[i][i] = code % q;
        code = Math.floor(code / q);
        if (A[i][i] < 2) fixed.push(i);
      }
      const d = n - fixed.length, r = rank(A,q);
      const rows = rank(fixed.map(i => A[i]),q);
      const cols = rank(A.map(row => fixed.map(j => row[j])),q);
      const square = rank(fixed.map(i => fixed.map(j => A[i][j])),q);
      if (d+rows+cols > 2*r || d+2*square > 2*r) throw Error(JSON.stringify(A));
      if (d && d+rows+cols === 2*r) ++equalityWithExceptional;
      ++count;
    }
  }
  return {q,n,symmetric,count,equalityWithExceptional};
}

function cap(k,r) {
  function spread(m) { return m === 0 ? 1n : 2n**BigInt(m)+1n; }
  const K=BigInt(k), m=Math.floor(r/2);
  if (r===0) return K-1n;
  if (r%2) return (2n*K-3n)*spread(m);
  const a=(K-1n)*spread(m), b=(3n*K-5n)*spread(m-1);
  return a>b?a:b;
}

function main() {
  const fields=[];
  for (const [q,limit,symmetric] of [[4,4,true],[8,3,true],[4,3,false]])
    for(let n=1;n<=limit;++n) fields.push(auditField(q,n,symmetric));
  let steps=0,absorptions=0;
  for (let k=4;k<=140;++k) for (let s=0;s<100;++s) {
    if (cap(k,s+1)<cap(k,s)+2n) throw Error("cap growth");
    ++steps;
    for (let d=0;d<=30;++d) {
      if (cap(k,s)+2n*BigInt(d)>cap(k,s+d)) throw Error("cap absorption");
      ++absorptions;
    }
  }
  return {fields,total:fields.reduce((a,row)=>a+row.count,0),
          tightWithExceptional:fields.reduce((a,row)=>a+row.equalityWithExceptional,0),
          capStepChecks:steps,capAbsorptionChecks:absorptions};
}
console.log(JSON.stringify(main(),null,2));

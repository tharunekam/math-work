'use strict';
// Run with node verify_context_free_b4_b5.js
function assert(ok, msg) { if (!ok) throw Error(msg); }
function permutations(elements) {
  if (!elements.length) return [[]];
  return elements.flatMap((a,i) => permutations(elements.filter((_,j) => j!==i)).map(p => [a,...p]));
}
function determinant(matrix) {
  if (!matrix.length) return 1;
  return matrix[0].reduce((sum, x, j) => sum + x*(j%2 ? -1 : 1)
    * determinant(matrix.slice(1).map(r => r.filter((_,k) => k!==j))), 0);
}
const perms = permutations([0,1,2,3]);
function conjugate(p, c) { return c.map((_,i) => c[p[c.indexOf(i)]]); }
const orbits = new Map();
let covered = 0;
for (const p of perms) for (const q of perms) for (const s of perms) {
  if ([0,1,2,3].some(i => new Set([i,p[i],q[i],s[i]]).size!==4)) continue;
  ++covered;
  const rep = perms.map(c => [p,q,s].map(r => conjugate(r,c).join('')).join(' ')).sort()[0];
  orbits.set(rep,(orbits.get(rep)||0)+1);
}
const expected = new Map([['1032 2301 3210',-24], ['1032 2310 3201',-3],
  ['1230 2301 3012',-32], ['1230 3012 2301',-25]]);
assert(covered===24 && orbits.size===4, 'conjugacy census');
for (const [rep,count] of orbits) {
  const [p,q,s] = rep.split(' ').map(w => [...w].map(Number));
  const rows = [];
  for (const [r,a,b] of [[q,-1,2],[s,1,1]]) for (let i=0; i<3; ++i) {
    const row = Array(8).fill(0);
    row[i]+=a; row[r[i]]-=a; row[4+i]+=b; row[4+p.indexOf(r[i])]-=b;
    rows.push(row.filter((_,j) => j!==0 && j!==4));
  }
  assert(count===6 && determinant(rows)===expected.get(rep), 'matching minor');
}
// Polynomial arrays list coefficients at degrees 0,1,2,3. Multiplication by t shifts them.
const xs=[[0,0,0,0],[0,1,-1,0],[0,0,-1,0],[0,-1,0,0],[0,1,-2,0]];
const ys=[[0,0,0,0],[1,-2,1,0],[1,0,0,0],[1,-1,1,0],[0,0,1,0]];
const permY=[1,0,4,2,3];
const match=[[0,1,2,3,4],[1,0,3,4,2],[2,3,4,0,1],[3,4,1,2,0]];
function projectPolynomial(x, y, form) {
  if (form===0) return x;
  if (form===1) return y;
  return x.map((a,i) => a + (form===2 ? y[i] : (i ? y[i-1] : 0)));
}
let identities = 0;
for (let form=0; form<4; ++form) for (let i=0; i<5; ++i) {
  const j=match[form][i];
  const lhs=projectPolynomial(xs[i],ys[i],form);
  const rhs=projectPolynomial(xs[j],ys[permY[j]],form);
  assert(lhs.every((a,m) => a===rhs[m]), 'formal switch identity');
  identities++;
}
const K=625n;
const values=[];
for (let u=0; u<=5; u++) for (let v=0; v<=5; v++) {
  let n=0n;
  for (const [tag,gap] of [[125,3*u],[25,v],[5,v],[1,u]])
    n=(n*K+BigInt(tag))*K**BigInt(gap);
  values.push(n);
}
const sums=new Set();
for (let a=0; a<values.length; a++) for (let b=0; b<=a; b++)
  for (let c=0; c<=b; c++) for (let d=0; d<=c; d++) {
    const total=values[a]+values[b]+values[c]+values[d];
    assert(!sums.has(total), 'numeric quartet collision');
    sums.add(total);
  }
console.log(JSON.stringify({matchings: covered, conjugacyClasses:orbits.size, symbolicIdentities:identities,
  quadraticWords:values.length, distinctFourSums:sums.size}));
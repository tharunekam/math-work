// Verify the bracket span and the symmetric quartic symbol by integer evaluations.
const prime = 1009;
function mod(a) { return ((a % prime) + prime) % prime; }
function rank(matrix) {
  if (!matrix.length) return 0;
  const a = matrix.map(row => row.map(mod));
  let r = 0;
  for (let c = 0; c < a[0].length && r < a.length; c++) {
    const selected = a.findIndex((row, i) => i >= r && row[c] !== 0);
    if (selected < 0) continue;
    [a[r], a[selected]] = [a[selected], a[r]];
    const pivot = a[r][c];
    for (let i = r+1; i < a.length; i++) {
      const q = a[i][c];
      if (!q) continue;
      for (let j = c; j < a[i].length; j++) a[i][j] = mod(pivot*a[i][j] - q*a[r][j]);
    }
    r++;
  }
  return r;
}
function tuples(n, k, start = 0) {
  if (!k) return [[]];
  const out = [];
  for (let i = start; i < n; i++)
    for (const tail of tuples(n,k-1,i)) out.push([i,...tail]);
  return out;
}
const sum = xs => xs.reduce((a,b) => a+b, 0);
const dot = (a,b) => sum(a.map((x,i) => x*b[i]));
const mv = (A,v) => A.map(row => dot(row,v));
const vector = (n,f) => Array.from({length:n}, (_,i) => f(i));
const plus = (a,b,r=1) => a.map((v,i) => v+r*b[i]);
const key = is => [...is].sort((a,b) => a-b).join(',');
const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
function need(ok, message) { if (!ok) throw Error(message); }
function perazzo(m) {
  const Y = m*(m+1)/2, entries = [];
  for (const [i,j] of tuples(m,2)) entries.push([entries.length,Y+i,Y+j,1]);
  return entries;
}
function check(name,n,entries,x,polarRank,support,checkSymbol) {
  const coeff = new Map(entries.map(([i,j,k,c]) => [key([i,j,k]),c]));
  const C = vector(n,i => vector(n,j => vector(n,k => coeff.get(key([i,j,k])) || 0)));
  const pair = (v,w) => C.map(M => dot(v,mv(M,w)));
  const F = v => pair(v,v);
  const tangents = C.map(Ci => mv(Ci,x));
  const brackets = [];
  for (let i = 0; i < n; i++) for (let j = 0; j < i; j++)
    brackets.push(plus(mv(C[i],tangents[j]),mv(C[j],tangents[i]),-1));
  need(rank(tangents) === polarRank && rank([...tangents,...brackets]) === support,name+' span');
  const idx = tuples(n,4), m = idx.length, sym = new Map(idx.map((t,i) => [key(t),i]));
  const Jslot = (i,j,k,l) => sym.get(key([i,j,k,l]));
  const diag = idx.map((_,i) => (17*i*i+3*i+1)%13-6);
  const J = (v,w,z) => vector(n,i => sum(v.flatMap((a,j) => w.flatMap((b,k) =>
    z.map((c,l) => a*b*c*diag[Jslot(i,j,k,l)])))));
  let identities = 0;
  for (let s = 1; s <= 11; s++) {
    const v = vector(n,i => ((s+3*i*i+i)%5)-2);
    const w = vector(n,i => ((3*s+2*i*i+1)%7)-3);
    const G = J(v,v,v), f = F(v), H = J(v,v,f);
    const original = plus(plus(pair(v,G).map(a => 2*a),J(f,v,v),5),J(v,v,f),-4);
    need(same(original,plus(pair(v,G).map(a => 2*a),H)),name+' symmetry');
    need(dot(v,original) === 3*dot(f,G),name+' contraction');
    const value = t => { const a = plus(v,w,t); return dot(F(a),J(a,a,a)); };
    const derivative60 = value(3)-9*value(2)+45*value(1)-45*value(-1)+9*value(-2)-value(-3);
    need(derivative60 === 60*dot(w,plus(pair(v,G).map(a => 2*a),H,3)),name+' derivative');
    identities+=3;
  }
  let symmetricRank = null, radicalKernel = null;
  if (checkSymbol) {
    const rows = [];
    for (const tuple of idx) {
      const v = vector(n,i => tuple.filter(t => t === i).length), f = F(v);
      const H = vector(n,() => Array(m).fill(0)), G = vector(n,() => Array(m).fill(0));
      for (let i=0;i<n;i++) for(let j=0;j<n;j++) for(let k=0;k<n;k++) for(let l=0;l<n;l++) {
        const h = Jslot(i,j,k,l);
        G[i][h] += v[j]*v[k]*v[l];
        H[i][h] += v[j]*v[k]*f[l];
      }
      for (let i=0;i<n;i++) {
        const row = H[i].slice(), mult = mv(C[i],v);
        for (let j=0;j<n;j++) for (let h=0;h<m;h++) row[h] += 2*mult[j]*G[j][h];
        rows.push(row);
      }
    }
    symmetricRank = rank(rows);
    radicalKernel = tuples(n-support,4).length;
    need(symmetricRank + radicalKernel === m,name+' quartic symbol');
  }
  return {name,dimension:n,polar_rank:polarRank,bracket_span:support,polynomial_identities:identities,
          symmetric_quartic_columns:checkSymbol?m:null,symmetric_quartic_rank:symmetricRank,radical_kernel_dimension:radicalKernel};
}
const cases = [
  ['binary harmonic',2,[[0,0,0,1],[0,1,1,-1]],[1,0],2,2,true],
  ['binary harmonic with a 2-dimensional radical',4,[[0,0,0,1],[0,1,1,-1]],[1,0,2,1],2,2,true],
  ['rank-one ternary',3,[[0,0,0,1]],[1,2,-1],1,1,true],
  ['ternary xyz',3,[[0,1,2,1]],[1,2,-1],3,3,true],
  ['binary Perazzo quadratic pencil',5,perazzo(2),[0,0,0,1,0],4,5,true],
  ['binary Perazzo with a radical',6,perazzo(2),[0,0,0,1,0,1],4,5,true],
  ['ternary Perazzo quadratic pencil',9,perazzo(3),[0,0,0,0,0,0,1,0,0],6,9,false]
];
console.log(JSON.stringify({prime,cases:cases.map(v => check(...v))},null,2));

"use strict";
const fs = require("node:fs");
function verifyTranspose(input) {
  function invariant(condition, description) {
    if (!condition) throw new Error(description);
  }
  function bitCount(n) {
    let count = 0;
    for (; n; n &= n - 1) count++;
    return count;
  }
  function entry(edge, triangle) {
    if ((triangle & edge) !== edge) return 0n;
    const extra = triangle ^ edge;
    invariant(bitCount(extra) === 1, "invalid simplex degree");
    return bitCount(edge & (extra - 1)) % 2 ? -1n : 1n;
  }
  function det(rows) {
    const a = rows.map(r => r.slice());
    const n = a.length;
    invariant(a.every(r => r.length === n), "square required");
    let previous = 1n, sign = 1n;
    for (let i = 0; i < n-1; i++) {
      let p = i;
      while (p < n && a[p][i] === 0n) p++;
      if (p === n) return 0n;
      if (p !== i) {
        [a[i],a[p]] = [a[p],a[i]];
        sign = -sign;
      }
      for (let j = i+1; j < n; j++) {
        for (let k = i+1; k < n; k++) {
          const x = a[j][k]*a[i][i]-a[j][i]*a[i][k];
          invariant(x % previous === 0n, "nonexact Bareiss division");
          a[j][k] = x / previous;
        }
      }
      previous = a[i][i];
    }
    return n ? sign*a[n-1][n-1] : 1n;
  }
  function gcd(a,b) {
    a = a < 0n ? -a : a;
    b = b < 0n ? -b : b;
    while (b !== 0n) [a,b]=[b,a%b];
    return a;
  }
  const results = [];
  const boards = input.cases["12-8"].exceptions;
  invariant(boards.length === 4, "expected four prime exceptions");
  for (const {edges,triangles} of boards) {
    invariant(new Set(edges).size===12 && new Set(triangles).size===12 && edges.every(e=>bitCount(e)===2) && triangles.every(t=>bitCount(t)===3),"bad labels");
    const square = edges.map(e=>triangles.map(t=>entry(e,t)));
    const d = det(square);
    invariant(d === 5n || d === -5n, "exception not determinant five");
    const other = new Set();
    for (let i=0;i<12;i++) for(let j=0;j<i;j++) {
      const r=triangles[i]&triangles[j];
      if(bitCount(r)===2 && !edges.includes(r)) other.add(r);
    }
    const extensions=[];
    for (const r of [...other].sort((a,b)=>a-b)) {
      const m=square.concat([triangles.map(t=>entry(r,t))]);
      const cof=m.map((_,i)=>(i%2===0?1n:-1n)*det(m.filter((_,j)=>i!==j)));
      const g=cof.reduce(gcd,0n);
      invariant(g>0n,"rank lost");
      const z=cof.map(x=>x/g);
      invariant(triangles.every((_,j)=>z.reduce((v,t,i)=>v+t*m[i][j],0n)===0n),"left kernel failure");
      extensions.push({extra_edge:r,cofactors:cof.map(String),primitive:z.map(String),unit:z.some(x=>x===1n||x===-1n)});
    }
    results.push({edges,triangles,signed_det:Number(d),extensions});
  }
  return results;
}
const input = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const results = verifyTranspose(input);
const output = results.map((board) => {
  const all = new Set();
  for (const triangle of board.triangles) {
    for (let bits = triangle; bits; bits &= bits - 1) all.add(triangle ^ (bits & -bits));
  }
  const occurrences = edge => board.triangles.filter(t => (t & edge) === edge).length;
  const extra = [...all].filter(e => !board.edges.includes(e)).sort((a,b) => a-b);
  return {signed_det: board.signed_det, selected_degrees: board.edges.map(occurrences), extra: extra.map(e => [e, occurrences(e)]), thick_extensions: board.extensions};
});
if (output.some(r => r.extra.length !== 10 || r.extra.some(([,degree]) => degree !== 1) || r.thick_extensions.length)) throw Error("unexpected repeated edge");
process.stdout.write(JSON.stringify(output, null, 2)+"\n");

"use strict";
// Independent enumeration of AP-equation flats, using integer row echelon
// forms and Fourier-Motzkin elimination of *strict* positivity inequalities.
// Run: node ap3_rref.js
function classifyWithRref(sites) {
  const n = sites - 1;
  if (!(Number.isInteger(sites) && sites >= 3 && sites <= 8))
    throw new Error("supported number of sites is 3..8");
  let largestIntermediate = 0;
  function checked(n) {
    if (!Number.isSafeInteger(n)) throw new Error("non-exact integer arithmetic");
    largestIntermediate = Math.max(largestIntermediate, Math.abs(n));
    return n;
  }
  const mul = (a, b) => checked(a*b), add = (a, b) => checked(a+b);
  function divide(a, b) {
    if (!b || a % b) throw new Error("noninteger quotient");
    return checked(a/b);
  }
  function gcd(a, b) {
    a = Math.abs(a); b = Math.abs(b);
    while (b !== 0) [a,b] = [b,a%b];
    return a;
  }
  function normalize(row, fixSign) {
    let divisor = row.reduce(gcd, 0);
    if (!divisor) return row;
    if (fixSign && row.find(x => x !== 0) < 0) divisor = -divisor;
    return row.map(x => divide(x,divisor));
  }
  const pivot = row => row.findIndex(x => x !== 0);
  function combination(a, ca, b, cb, fixSign) {
    return normalize(a.map((x,i) => add(mul(ca,x),mul(cb,b[i]))),fixSign);
  }
  function dot(a,b) {
    return a.reduce((sum,x,i) => add(sum,mul(x,b[i])),0);
  }

  const equations = [], steps = [];
  for (let i=0; i<sites; ++i) for (let j=i+1; j<sites; ++j)
    for (let k=j+1; k<sites; ++k) {
      equations.push(Array.from({length:n},(_,t) =>
        i<=t && t<j ? 1 : j<=t && t<k ? -1 : 0));
      steps.push(Array.from({length:n},(_,t) => Number(i<=t && t<j)));
    }

  // Reduced rows are scaled to primitive integers with positive pivot.
  // This is a canonical representation of a rational rowspace.
  function appendRow(rows, equation) {
    let reduced = equation;
    for (const row of rows) {
      const i=pivot(row);
      if (reduced[i]) reduced=combination(reduced,row[i],row,-reduced[i],true);
    }
    const j=pivot(reduced);
    if (j<0) throw new Error("dependent equation given to appendRow");
    const result=rows.map(row => row[j] ?
      combination(row,reduced[j],reduced,-row[j],true) : row);
    result.push(normalize(reduced,true));
    result.sort((a,b) => pivot(a)-pivot(b));
    return result;
  }
  function nullspace(rows) {
    const pivots=rows.map(pivot), basis=[];
    let common=1;
    for (const row of rows) {
      const v=row[pivot(row)]; common=mul(divide(common,gcd(common,v)),v);
    }
    for (let j=0;j<n;++j) if (!pivots.includes(j)) {
      const b=Array(n).fill(0); b[j]=common;
      for (const row of rows) b[pivot(row)]=mul(-row[j],divide(common,row[pivot(row)]));
      basis.push(normalize(b,false));
    }
    return basis;
  }

  // Seek t with B*t strictly positive in *all* the gap coordinates.
  // Eliminate one coordinate at a time. A one-sided variable can be
  // chosen large enough to satisfy every finite bound in its direction.
  function strictlyFeasible(basis) {
    if (!basis.length) return false;
    let dim=basis.length, inequalities=Array.from({length:n},(_,i) => basis.map(v=>v[i]));
    while (inequalities.length) {
      if (inequalities.some(row => row.every(x=>x===0)) || dim===0) return false;
      let column=0, best=Infinity;
      for (let i=0;i<dim;++i) {
        let p=0,m=0;
        for (const row of inequalities) {p+=Number(row[i]>0); m+=Number(row[i]<0);}
        if (p*m<best) {best=p*m; column=i;}
      }
      const pos=inequalities.filter(row=>row[column]>0);
      const neg=inequalities.filter(row=>row[column]<0);
      const out=inequalities.filter(row=>row[column]===0);
      for (const p of pos) for (const q of neg)
        out.push(combination(p,-q[column],q,p[column],false));
      const unique=new Map();
      for (const row of out) {
        const shortened=row.filter((_,i)=>i!==column);
        unique.set(shortened.join(","),shortened);
      }
      inequalities=[...unique.values()];
      --dim;
    }
    return true;
  }

  let layer=[[]], tests=0;
  const levels=[], histogram=Array(equations.length+1).fill(0);
  while (layer.length) {
    levels.push(layer.length);
    const next=[], seen=new Set();
    for (const rowspace of layer) {
      const basis=nullspace(rowspace), directions=new Set();
      for (let j=0;j<equations.length;++j) {
        if (basis.every(b=>dot(equations[j],b)===0)) {
          directions.add(basis.map(b=>dot(steps[j],b)).join(","));
          continue;
        }
        if (rowspace.length===n-1) continue;
        const extension=appendRow(rowspace,equations[j]);
        const key=extension.map(r=>r.join(",")).join(";");
        if (seen.has(key)) continue;
        seen.add(key); ++tests;
        if (strictlyFeasible(nullspace(extension))) next.push(extension);
      }
      ++histogram[directions.size];
    }
    layer=next;
  }
  while (histogram.at(-1)===0) histogram.pop();
  return {sites,maximum:histogram.length-1,levels,histogram,
    distinctCandidateSpaces:tests,largestIntermediate};
}
function runRref() {
  return [7,8].map(classifyWithRref);
}

if (require.main === module) process.stdout.write(JSON.stringify(runRref(), null, 2) + "\n");

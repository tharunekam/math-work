import {pathToFileURL} from "node:url";
// node field-presentation-ranks.mjs > predicted.tsv
// Sorted output can be compared byte-for-byte with verify-field-presentations.cpp.
const q = 3 ** 7;
const period = q - 1;
const digit = (v, j) => Math.floor(v / 3 ** j) % 3;
const addTable = new Uint16Array(q * q);
const minus = new Uint16Array(q);
for (let a = 0; a < q; a++) {
  for (let b = 0; b < q; b++) {
    const higher = addTable[Math.floor(a / 3) * q + Math.floor(b / 3)];
    addTable[a * q + b] = (a + b) % 3 + 3 * higher;
  }
  minus[a] = addTable[a * q + a];
}
const add = (a, b) => addTable[a * q + b];

const rows = ["010000","000010","211222","001000","100000","011111","000000","000100","000001"];
const phases = [2,2,0,2,0,1,0,0,1];
const triples = ["018","238","458","678","027","147","367","587","034","154","274","684","046","136","286","576","053","123","463","783","065","185","245","375","071","261","351","481","082","172","342","562","160","250","380","470"];
const point = (i, shift) => 3 * parseInt(rows[i], 3) + (phases[i] + shift) % 3;
const labels = new Map([[1, 0]]);
for (const triple of triples) {
  const [x, y, z] = [...triple].map((i, j) => point(Number(i), Number(j === 2)));
  const total = add(add(x, y), z);
  for (const [u, v] of [[x, y], [y, z], [z, x]]) {
    const diff = add(u, minus[v]);
    const axis = Math.min(diff, minus[diff]);
    if (labels.has(axis)) throw new Error("Original direction repeated");
    labels.set(axis, total);
  }
}
if (labels.size !== 109) throw new Error("Original direction roster mismatch");
const data = [...labels.entries()].sort(([a], [b]) => a - b);
const outputs = Array.from({length: 7}, (_, j) => Uint8Array.from(data, ([, y]) => digit(y, j)));

function possibleOrbits() {
  const seen = new Set();
  const orbits = [];
  for (let e = 2; e <= period; e += 2) {
    if (seen.has(e)) continue;
    let power = e;
    const orbit = [];
    do {
      seen.add(power);
      orbit.push(power);
      power = 3 * power % period || period;
    } while (power !== e);
    orbits.push({exponent:e, max:Math.max(...orbit), size:orbit.length});
  }
  return orbits.sort((a,b) => a.max - b.max);
}

class Basis {
  constructor() {
    this.pivots = [];
    this.rank = 0;
  }
  add(vector) {
    const row = vector.slice();
    for (let j = 0; j < row.length; j++) {
      const coefficient = row[j];
      if (coefficient === 0) continue;
      const pivot = this.pivots[j];
      if (pivot === undefined) {
        if (coefficient === 2)
          for (let i = j; i < row.length; i++) row[i] = 2 * row[i] % 3;
        this.pivots[j] = row;
        this.rank++;
        return;
      }
      for (let i = j; i < row.length; i++)
        row[i] = (row[i] + 6 - coefficient * pivot[i]) % 3;
    }
  }
}

// For a degree-seven irreducible, the class of X has order 1093 or 2186.
// Since 1093 is prime and an irreducible root is outside F3, one of X,-X
// generates the full group. The norm determines the required sign.
function logarithmTable(modulus) {
  if (modulus % 3 === 0) return;
  const exp = new Uint16Array(period);
  const log = new Int16Array(q).fill(-1);
  let x = 1;
  const remainders = [0, minus[modulus], modulus];
  for (let i = 0; i < period; i++) {
    if (log[x] !== -1) return;
    exp[i] = x;
    log[x] = i;
    const product = add(3 * (x % 729), remainders[Math.floor(x / 729)]);
    x = modulus % 3 === 1 ? product : minus[product];
  }
  if (x === 1) return {exp, log};
}

const extrema = process.argv.includes("--extrema");
const dot = new Uint8Array(extrema ? q * q : 0);
if (extrema) for (let a = 0; a < q; a++) for (let b = 0; b < q; b++)
  dot[a*q+b] = (a%3 * (b%3) + dot[Math.floor(a/3)*q+Math.floor(b/3)]) % 3;
function dependencies(source) {
  const residual = outputs.map(column => {
    const v = column.slice();
    for(let j=0;j<v.length;j++) {
      const pivot = source.pivots[j], c=v[j];
      if (!c || !pivot) continue;
      for(let k=j;k<v.length;k++) v[k]=(v[k]+6-c*pivot[k])%3;
    }
    return v;
  });
  const checks = new Basis(), linear=[];
  for(let j=0;j<data.length;j++) {
    const v=Uint8Array.from(residual,row=>row[j]), old=checks.rank;
    checks.add(v);
    if (old!==checks.rank) linear.push(v.reduceRight((n,t)=>3*n+t,0));
  }
  return linear;
}
const across=[[],[]].map(()=>({min:Array(q).fill(Infinity),max:Array(q).fill(0),firstAtMinimum:Array(q).fill(null)}));


function project(modulus, exp, log, orbits) {
  const assigned=[new Uint16Array(q),new Uint16Array(q)];
  const trace = new Uint8Array(period);
  for (let k = 0; k < period; k++) {
    let value = 0;
    let j = k;
    for (let r = 0; r < 7; r++) {
      value = add(value, exp[j]);
      j = 3 * j % period;
    }
    if (value >= 3) throw new Error("Trace outside F3");
    trace[k] = value;
  }
  const logs = data.map(([x]) => log[x]);
  const zero = [new Basis(), new Basis()];
  const free = [new Basis(), new Basis()];
  const one = new Uint8Array(data.length).fill(1);
  for (const b of free) b.add(one);
  for (const y of outputs) {zero[1].add(y); free[1].add(y);}
  const previous = [0,0];
  const changes = [];
  for (const orbit of orbits) {
    for (let j = 0; j < orbit.size; j++) {
      const coefficient = log[3 ** j];
      const column = Uint8Array.from(logs, l => trace[(coefficient + orbit.exponent*l) % period]);
      for (const b of [...zero,...free]) b.add(column);
    }
    for (const [k, [bare, withOutput]] of [zero,free].entries()) {
      const dim = 7 + bare.rank - withOutput.rank;
      if (dim !== previous[k]) {
        changes.push([modulus,1-k,orbit.max,dim]);
        if (extrema) {
        const constraints=dependencies(bare);
        if(7-constraints.length!==dim) throw Error('Wrong scalar dual rank');
        let eligible=0;
        for(let a=0;a<q;a++) if(constraints.every(v=>dot[a*q+v]===0)) {
          eligible++;
          if(a===0||assigned[k][a])continue;
          assigned[k][a]=orbit.max;
          const c=across[k];
          if(orbit.max<c.min[a]) {c.min[a]=orbit.max;c.firstAtMinimum[a]=modulus;}
          c.max[a]=Math.max(c.max[a],orbit.max);
        }
        if(eligible!==3**dim)throw Error('Wrong number of scalar solutions');
        }
      }
      previous[k] = dim;
    }
    if (previous.every(d => d === 7)) return changes;
  }
  throw new Error("Incomplete interpolation");
}

function vectorInterpolant(p, field, zero) {
 const {exp,log}=field;
 const mul=(a,b)=>a===0||b===0?0:exp[(log[a]+log[b])%period];
 const divide=(a,b)=>{if(b===0)throw Error('duplicate square');return a===0?0:exp[(period+log[a]-log[b])%period];};
 const points=data.map(([x])=>mul(x,x));
 const coefficients=data.map(([,v])=>v);
 if(zero){points.unshift(0);coefficients.unshift(0);}
 for(let level=1;level<points.length;level++)for(let j=points.length-1;j>=level;j--) {
  coefficients[j]=divide(add(coefficients[j],minus[coefficients[j-1]]),add(points[j],minus[points[j-level]]));
 }
 let top=coefficients.length-1;while(top>0&&coefficients[top]===0)top--;
 function at(z){let y=coefficients[top];for(let i=top-1;i>=0;i--)y=add(coefficients[i],mul(y,add(z,minus[points[i]])));return y;}
 for (const [x,y] of data) if(at(mul(x,x))!==y)throw Error('original interpolation mismatch');
 return [p,+zero,2*top,coefficients[top],at(0)];
}

export {q,period,data,labels,add,minus,logarithmTable};
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const vectorMode = process.argv.includes("--vector");
  const orbits = possibleOrbits();
  let moduli = 0;
  for (let p = 1; p < q; p++) {
    const field = logarithmTable(p);
    if (!field) continue;
    moduli++;
    if (vectorMode) {
      for (const zero of [false,true]) console.log(vectorInterpolant(p,field,zero).join(" "));
      continue;
    }
    const changes=project(p, field.exp, field.log, orbits);
    if(!extrema) for(const row of changes) console.log(row.join(" "));
  }
  if (moduli !== 312) throw new Error("Irreducible roster mismatch");

  if(extrema) for(const [j,group] of across.entries()) for(let a=1;a<q;a++)
    console.log([1-j,a,group.min[a],group.max[a],group.firstAtMinimum[a]].join(" "));

}

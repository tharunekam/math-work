// Exact rank certificate for C_002=1, C_112=b, C_222=c with b nonzero.
// Rows are vector components times sorted degree-four input monomials.
// Columns are (derivative coordinate, sorted cubic-coordinate triple).
"use strict";

function triples(n) {
  const result = [];
  for (let i = 0; i < n; i++)
    for (let j = i; j < n; j++)
      for (let k = j; k < n; k++) result.push([i, j, k]);
  return result;
}

const cubicTriples = triples(3);
const basis = [];
for (let derivative = 0; derivative < 3; derivative++)
  for (const triple of cubicTriples) basis.push([derivative, ...triple]);

function sameTriple(i, j, k, target) {
  return [i, j, k].sort((a, b) => a - b).join(",") === target.join(",");
}

// Each tensor entry is [constant coefficient, b coefficient, c coefficient].
function cubicEntry(i, j, k) {
  const key = [i, j, k].sort((a, b) => a - b).join(",");
  if (key === "0,0,2") return [1n, 0n, 0n];
  if (key === "1,1,2") return [0n, 1n, 0n];
  if (key === "2,2,2") return [0n,0n,1n];
  return [0n, 0n, 0n];
}

function buildMatrix() {
  const rows = new Map();
  function add(output, inputs, column, multiple, entry) {
    if (entry.every(x => x === 0n)) return;
    // Match the four input-variable labels 1,2,3 in the independently built matrix.
    const key = [output, ...inputs.map(i => i + 1).sort((a, b) => a - b)].join(",");
    if (!rows.has(key)) rows.set(key, basis.map(() => [0n, 0n, 0n]));
    const cell = rows.get(key)[column];
    cell[0] += multiple * entry[0];
    cell[1] += multiple * entry[1];
    cell[2] += multiple * entry[2];
  }

  for (let column = 0; column < basis.length; column++) {
    const [w, ...target] = basis[column];
    for (let output = 0; output < 3; output++)
      for (let a = 0; a < 3; a++)
        for (let b = 0; b < 3; b++)
          for (let c = 0; c < 3; c++)
            for (let d = 0; d < 3; d++) {
              if (sameTriple(b, c, d, target))
                add(output, [a, w, c, d], column, 2n, cubicEntry(output, a, b));
              if (sameTriple(output, c, d, target))
                add(output, [a, b, c, d], column, 5n, cubicEntry(w, a, b));
              if (sameTriple(output, a, b, target))
                add(output, [w, a, c, d], column, -4n, cubicEntry(b, c, d));
            }
  }
  // Coefficients in the first expression sum over b, whereas its J indicator
  // includes b. The second expression has no b in its J indicator; here b belongs
  // to C(w,a,b). All four nested sums are required.
  const keys = [...rows.keys()].filter(key => rows.get(key).some(cell => cell.some(Boolean))).sort();
  return { keys, matrix: keys.map(key => rows.get(key)) };
}

function determinant(matrix) {
  const a = matrix.map(row => row.map(BigInt));
  let previous = 1n;
  let sign = 1n;
  for (let column = 0; column < a.length - 1; column++) {
    let pivotRow = column;
    while (pivotRow < a.length && a[pivotRow][column] === 0n) pivotRow++;
    if (pivotRow === a.length) return 0n;
    if (pivotRow !== column) {
      [a[pivotRow], a[column]] = [a[column], a[pivotRow]];
      sign = -sign;
    }
    const pivot = a[column][column];
    for (let row = column + 1; row < a.length; row++)
      for (let j = column + 1; j < a.length; j++) {
        const numerator = pivot * a[row][j] - a[row][column] * a[column][j];
        if (numerator % previous !== 0n) throw Error("nonexact Bareiss division");
        a[row][j] = numerator / previous;
      }
    for (let row = column + 1; row < a.length; row++) a[row][column] = 0n;
    previous = pivot;
  }
  return sign * a.at(-1).at(-1);
}

function trim(polynomial) {
  while (polynomial.length > 1 && polynomial.at(-1) === 0n) polynomial.pop();
  return polynomial;
}
function addPolynomials(a, b) {
  return trim(Array.from({ length: Math.max(a.length, b.length) },
    (_, i) => (a[i] || 0n) + (b[i] || 0n)));
}
function scalePolynomial(a, scale) {
  return trim(a.map(coefficient => coefficient * scale));
}
function multiplyPolynomials(a, b) {
  const result = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) result[i + j] += a[i] * b[j];
  return trim(result);
}
function interpolate(values) {
  const degreeBound = values.length - 1;
  const factorial = [1n];
  for (let i = 1; i <= degreeBound; i++) factorial.push(factorial.at(-1) * BigInt(i));
  const denominator = factorial[degreeBound];
  let differences = values.slice();
  let falling = [1n];
  let numerator = [0n];
  for (let degree = 0; degree <= degreeBound; degree++) {
    numerator = addPolynomials(numerator,
      scalePolynomial(falling, differences[0] * (denominator / factorial[degree])));
    differences = differences.slice(1).map((value, i) => value - differences[i]);
    falling = multiplyPolynomials(falling, [-BigInt(degree), 1n]);
  }
  if (numerator.some(coefficient => coefficient % denominator !== 0n))
    throw Error("nonintegral interpolated coefficient");
  return trim(numerator.map(coefficient => coefficient / denominator));
}

// All normalizations divide only by nonzero integers and powers of b.
function bivariateLibrary() {
  const exponent = key => key.split(",").map(Number);
  function order(a,b) { const x=exponent(a),y=exponent(b);return x[1]-y[1]||x[0]-y[0]; }
  function leading(p) { return [...p.keys()].sort(order).at(-1); }
  function integerGcd(a,b) { a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a; }
  function normalize(p) {
    p=new Map([...p].filter(([,v])=>v!==0n));
    if(p.size===0)return p;
    const leastB=Math.min(...[...p.keys()].map(k=>exponent(k)[0]));
    if(leastB>0)p=new Map([...p].map(([k,v])=>{const [b,c]=exponent(k);return[[b-leastB,c].join(","),v]}));
    let g=[...p.values()].reduce(integerGcd,0n);
    if(p.get(leading(p))<0n)g=-g;
    return new Map([...p].map(([k,v])=>[k,v/g]));
  }
  function add(p,q) { const result=new Map(p);for(const[k,v]of q)result.set(k,(result.get(k)||0n)+v);return new Map([...result].filter(([,v])=>v!==0n)); }
  function shift(p,b,c,scale=1n) {return new Map([...p].map(([k,v])=>{const[x,y]=exponent(k);return[[x+b,y+c].join(","),scale*v]}));}
  function remainder(p,basis) {
    p=normalize(p);let steps=0;
    for(;;) {
      let found=false;
      for(const key of [...p.keys()].sort(order).reverse()) {
        const [b,c]=exponent(key);
        const q=basis.find(q=>{const[e,f]=exponent(leading(q));return e<=b&&f<=c});
        if(!q)continue;
        const lead=leading(q),[e,f]=exponent(lead);
        p=normalize(add(shift(p,0,0,q.get(lead)),shift(q,b-e,c-f,-p.get(key))));
        found=true;break;
      }
      if(!found)return p;
      if(++steps>10000)throw Error("reduction limit");
    }
  }
  function groebner(polynomials) {
    const basis=[],pairs=[];
    function insert(p) {
      p=remainder(p,basis);
      if(p.size===0)return;
      for(let i=0;i<basis.length;i++)pairs.push([i,basis.length]);
      basis.push(p);
    }
    for(const p of polynomials)insert(p);
    let cursor=0;
    while(cursor<pairs.length) {
      if(basis.some(p=>p.size===1&&p.has("0,0")))break;
      const [i,j]=pairs[cursor++],f=basis[i],g=basis[j];
      const fk=leading(f),gk=leading(g),[fb,fc]=exponent(fk),[gb,gc]=exponent(gk);
      const mb=Math.max(fb,gb),mc=Math.max(fc,gc);
      const s=add(shift(f,mb-fb,mc-fc,g.get(gk)),shift(g,mb-gb,mc-gc,-f.get(fk)));
      insert(s);
      if(cursor>3000)throw Error("pair limit");
    }
    const reduced=[];
    for(let i=0;i<basis.length;i++) {
      const r=remainder(basis[i],basis.filter((_,j)=>j!==i));
      if(r.size&&!reduced.some(p=>[...p].map(([k,v])=>k+"="+v).sort().join("|")===[...r].map(([k,v])=>k+"="+v).sort().join("|")))reduced.push(r);
    }
    return {basis,reduced,pairs_processed:cursor,pairs_total:pairs.length};
  }
  return {normalize,remainder,groebner,leading,exponent};
}

const selectors = {
  "10": [
    [
      0,
      3,
      5,
      10,
      12,
      14,
      16
    ],
    [
      0,
      3,
      5,
      10,
      12,
      16,
      23
    ],
    [
      0,
      3,
      5,
      10,
      12,
      16,
      32
    ]
  ],
  "11": [
    [
      4,
      11,
      13,
      17,
      22,
      24,
      31
    ],
    [
      4,
      11,
      17,
      22,
      31,
      36,
      38
    ],
    [
      4,
      11,
      13,
      17,
      22,
      24,
      38
    ],
    [
      4,
      11,
      13,
      17,
      22,
      24,
      36
    ]
  ],
  "00": [
    [
      2,
      7,
      9,
      19,
      26,
      28,
      30,
      33,
      35
    ],
    [
      2,
      7,
      9,
      19,
      26,
      28,
      30,
      33,
      40
    ],
    [
      2,
      7,
      9,
      19,
      26,
      28,
      30,
      35,
      42
    ]
  ],
  "01": [
    [
      1,
      6,
      8,
      15,
      18,
      20,
      27
    ],
    [
      1,
      6,
      8,
      15,
      18,
      20,
      29
    ],
    [
      1,
      6,
      8,
      15,
      18,
      20,
      34
    ]
  ]
};
const targets = {
  "10": [
    [
      [
        0,
        0,
        "1"
      ]
    ]
  ],
  "11": [
    [
      [
        0,
        0,
        "1"
      ],
      [
        2,
        0,
        "-2"
      ],
      [
        4,
        0,
        "1"
      ]
    ],
    [
      [
        0,
        0,
        "-23"
      ],
      [
        1,
        0,
        "-61"
      ],
      [
        2,
        0,
        "-19"
      ],
      [
        3,
        0,
        "19"
      ],
      [
        0,
        1,
        "28"
      ]
    ]
  ],
  "01": [
    [
      [
        0,
        0,
        "1"
      ]
    ]
  ],
  "00": [
    [
      [
        0,
        1,
        "1"
      ]
    ],
    [
      [
        0,
        0,
        "1"
      ],
      [
        1,
        0,
        "-1"
      ],
      [
        2,
        0,
        "-1"
      ],
      [
        3,
        0,
        "1"
      ]
    ]
  ]
};

const data = { basis, ...buildMatrix() };
const parity = indices => [
  indices.filter(i => i === 0).length % 2,
  indices.filter(i => i === 1).length % 2
].join("");
const groups = {};
for (const key of ["00","01","10","11"]) groups[key] = { columns:[], rows:[] };
for (let column=0; column<basis.length; column++) groups[parity(basis[column])].columns.push(column);
for (let row=0; row<data.keys.length; row++) {
  const [output,...inputs] = data.keys[row].split(",").map(Number);
  groups[parity([output,...inputs.map(i => i-1)])].rows.push(row);
}
for (let row=0; row<data.matrix.length; row++)
  for (let column=0; column<basis.length; column++)
    if (data.matrix[row][column].some(Boolean) &&
        !Object.values(groups).some(group => group.rows.includes(row) && group.columns.includes(column)))
      throw Error("off-block entry");

function polynomialFor(rows,columns) {
  const degree = columns.length;
  const values = [];
  for (let b=0; b<=degree; b++) {
    const across = [];
    for (let c=0; c<=degree; c++) {
      const numeric = rows.map(i => columns.map(j => {
        const v=data.matrix[i][j];
        return v[0]+BigInt(b)*v[1]+BigInt(c)*v[2];
      }));
      across.push(determinant(numeric));
    }
    values.push(interpolate(across));
  }
  const terms = [];
  for (let cPower=0; cPower<=degree; cPower++) {
    const bPolynomial = interpolate(values.map(row => row[cPower] || 0n));
    for (let bPower=0; bPower<bPolynomial.length; bPower++)
      if (bPolynomial[bPower] !== 0n) {
        if (bPower+cPower>degree) throw Error("determinant total-degree bound");
        terms.push([bPower,cPower,String(bPolynomial[bPower])]);
      }
  }
  // Independent evaluations outside the interpolation grid.
  for (const [b,c] of [[-2n,5n],[11n,13n]]) {
    const actual=determinant(rows.map(i => columns.map(j => {
      const v=data.matrix[i][j];return v[0]+b*v[1]+c*v[2];
    })));
    const interpolated=terms.reduce((sum,[i,j,value]) =>
      sum+BigInt(value)*b**BigInt(i)*c**BigInt(j),0n);
    if(actual!==interpolated)throw Error("extra bivariate evaluation");
  }
  return terms;
}
const asPolynomial = terms => new Map(terms.map(([b,c,value]) => [[b,c].join(","),BigInt(value)]));
const serialize = polynomial => [...polynomial].map(([key,value]) =>
  [...key.split(",").map(Number),String(value)]);
const algebra = bivariateLibrary();
const certificates = {};
for (const [key,group] of Object.entries(groups)) {
  const minors=selectors[key].map(rows => ({
    rows, columns:group.columns, terms:polynomialFor(rows,group.columns)
  }));
  const derived=algebra.groebner(minors.map(minor => asPolynomial(minor.terms)));
  for(const target of targets[key])
    if(algebra.remainder(asPolynomial(target),derived.basis).size!==0)
      throw Error("claimed consequence is not derived");
  certificates[key]={
    row_count:group.rows.length,
    column_count:group.columns.length,
    minors,
    derived_polynomials:targets[key],
    intermediate_polynomials:derived.basis.map(serialize),
    polynomial_pairs_processed:derived.pairs_processed
  };
}

// Exact rational elimination verifies the ranks at the three exceptional points.
function gcdInteger(a,b) {
  a=a<0n?-a:a;b=b<0n?-b:b;
  while(b!==0n)[a,b]=[b,a%b];
  return a;
}
function rational(numerator,denominator=1n) {
  if(denominator===0n)throw Error("zero denominator");
  if(denominator<0n){numerator=-numerator;denominator=-denominator;}
  const divisor=gcdInteger(numerator,denominator);
  return[numerator/divisor,denominator/divisor];
}
const subtract=(a,b)=>rational(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
const multiplyRational=(a,b)=>rational(a[0]*b[0],a[1]*b[1]);
const divideRational=(a,b)=>rational(a[0]*b[1],a[1]*b[0]);
function rationalKernel(integerMatrix) {
  const matrix=integerMatrix.map(row=>row.map(value=>rational(value)));
  const pivots=[];
  let nextRow=0;
  for(let column=0;column<30;column++){
    let pivot=nextRow;
    while(pivot<matrix.length&&matrix[pivot][column][0]===0n)pivot++;
    if(pivot===matrix.length)continue;
    [matrix[pivot],matrix[nextRow]]=[matrix[nextRow],matrix[pivot]];
    const leading=matrix[nextRow][column];
    matrix[nextRow]=matrix[nextRow].map(value=>divideRational(value,leading));
    for(let row=0;row<matrix.length;row++){
      if(row===nextRow||matrix[row][column][0]===0n)continue;
      const factor=matrix[row][column];
      matrix[row]=matrix[row].map((value,j)=>subtract(value,multiplyRational(factor,matrix[nextRow][j])));
    }
    pivots.push(column);nextRow++;
  }
  const kernel=[];
  for(let free=0;free<30;free++){
    if(pivots.includes(free))continue;
    const vector=Array.from({length:30},()=>[0n,1n]);
    vector[free]=[1n,1n];
    for(let row=0;row<pivots.length;row++)vector[pivots[row]]=[-matrix[row][free][0],matrix[row][free][1]];
    const denominator=vector.reduce((lcm,value)=>lcm/gcdInteger(lcm,value[1])*value[1],1n);
    let integers=vector.map(value=>value[0]*(denominator/value[1]));
    const divisor=integers.reduce(gcdInteger,0n);
    integers=integers.map(value=>value/divisor);
    for(const row of integerMatrix)
      if(row.reduce((sum,value,j)=>sum+value*integers[j],0n)!==0n)
        throw Error("exceptional null vector");
    kernel.push(integers.map(String));
  }
  return{rank:pivots.length,kernel};
}
const exceptional = [[1n,0n,29],[-1n,0n,28],[1n,3n,29]].map(([b,c,rank])=>{
  const matrix=data.matrix.map(row=>row.map(v=>v[0]+b*v[1]+c*v[2]));
  const result=rationalKernel(matrix);
  if(result.rank!==rank)throw Error("exceptional rank");
  return{b:String(b),c:String(c),...result};
});
console.log(JSON.stringify({
  status:"passed",
  arithmetic:"exact integer interpolation, localized polynomial identities and rational elimination",
  localization:"b is nonzero; all divisions are by nonzero integers or common powers of b",
  rows:data.keys,
  columns:basis,
  block_certificates:certificates,
  exceptional
},null,2));

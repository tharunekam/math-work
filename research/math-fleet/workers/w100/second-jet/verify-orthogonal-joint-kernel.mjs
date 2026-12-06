// Exact evaluation of the coupled equations on cubic coordinate basis vectors.
const prime = 1009;
const mod = x => (x % prime + prime) % prime;
const dot = (a, b) => a.reduce((s, x, i) => s + x*b[i], 0);
const zeros = n => Array(n).fill(0);

function product(terms, x, y) {
  const out = zeros(x.length);
  for (const [i,j,k,t] of terms) out[i] += t*x[j]*y[k];
  return out;
}

function entries(a, b, c, t) {
  const triples = [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]];
  return [...new Set(triples.map(xs => xs.join(",")))].map(key => [...key.split(",").map(Number),t]);
}

function lattice(d, budget) {
  if (d === 0) return [[]];
  const xs = [];
  for (let k=0; k<=budget; k++)
    for (const rest of lattice(d-1,budget-k)) xs.push([k,...rest]);
  return xs;
}

function kernel(d, raw) {
  const C = raw.flatMap(t => entries(...t));
  const m = [];
  for (let i=0; i<d; i++) for (let j=0; j<d; j++) m.push([i,j]);
  const cubics = [];
  for (let i=0;i<d;i++) for(let j=i;j<d;j++) for(let k=j;k<d;k++)
    cubics.push(entries(i,j,k,1));
  const columns = m.length + cubics.length;
  const pivots = Array(columns).fill(null);
  let rank = 0;
  function add(row) {
    for (let j=0;j<columns;j++) {
      const v=mod(row[j]);
      if (!v) continue;
      const pivot=pivots[j];
      if (pivot) {
        for (let k=j;k<columns;k++) row[k]=mod(row[k]-v*pivot[k]);
      } else {
        let inv=1;
        while (mod(v*inv)!==1) inv++;
        pivots[j]=row.map(x=>mod(x*inv));
        rank++;
        return;
      }
    }
  }
  for (const x of lattice(d,4)) {
    const F=product(C,x,x);
    const rows=Array.from({length:d+1},()=>[]);
    for (const [i,j] of m) {
      const mx=zeros(d), mf=zeros(d);
      mx[i]=x[j]; mf[i]=F[j];
      const c=product(C,x,mx), c2=product(C,x,c), cmf=product(C,x,mf), cmxf=product(C,mx,F);
      rows[0].push(5*dot(mf,F)-4*dot(c,F));
      for(let a=0;a<d;a++) rows[a+1].push(2*c2[a]+5*cmf[a]-2*cmxf[a]);
    }
    for (const D of cubics) {
      const cg=product(C,x,product(D,x,x)), df=product(D,x,F);
      rows[0].push(0);
      for(let a=0;a<d;a++) rows[a+1].push(cg[a]-2*df[a]);
    }
    for (const row of rows) add(row);
  }
  return {dimension:d, columns, rank, nullity:columns-rank};
}

const harmonic = (i,j,w=1) => [[i,i,i,w],[i,j,j,-w]];
const line = i => [[i,i,i,1]];
const examples=[
  ["harmonic binary",2,harmonic(0,1),1],
  ["nonharmonic binary",2,[[0,0,0,1],[0,1,1,2],[1,1,1,1]],0],
  ["line and two radical directions",3,line(0),10],
  ["harmonic binary and radical line",3,harmonic(0,1),5],
  ["harmonic binary and active line",3,[...harmonic(0,1),...line(2)],1],
  ["two harmonic binary factors",4,[...harmonic(0,1),...harmonic(2,3,2)],2],
  ["two harmonic binary factors and radical line",5,[...harmonic(0,1),...harmonic(2,3,2)],8],
  ["zero cubic in dimension four",4,[],36]
];
const results = examples.map(([name,d,terms,expected])=>{
  const row=kernel(d,terms);
  if(row.nullity!==expected) throw Error(JSON.stringify({name,row,expected}));
  return {name,...row};
});
console.log(JSON.stringify({prime,results},null,2));

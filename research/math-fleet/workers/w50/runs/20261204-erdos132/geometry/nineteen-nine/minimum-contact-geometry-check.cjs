'use strict';
function polynomialChecks() {
  const add = (...polynomials) => {
    const result = new Map();
    for (const polynomial of polynomials) for (const [key,value] of polynomial) {
      result.set(key,(result.get(key) || 0n)+value);
    }
    for (const [key,value] of result) if (!value) result.delete(key);
    return result;
  };
  const scale = (polynomial,value) => new Map([...polynomial].map(([key,c]) => [key,c*BigInt(value)]));
  const multiply = (...polynomials) => polynomials.reduce((left,right) => {
    const result = new Map();
    for (const [a,x] of left) for (const [b,y] of right) {
      const key = [...a].map((value,index) => Number(value)+Number(b[index])).join('');
      result.set(key,(result.get(key) || 0n)+x*y);
    }
    return result;
  },new Map([['000000',1n]]));
  const variables = Array.from({length:6},(_,index) =>
    new Map([[Array.from({length:6},(_,j) => Number(index === j)).join(''),1n]]));
  const [a,b,c,d,e,f] = variables;
  const A = add(multiply(a,a),multiply(b,b));
  const B = add(multiply(c,c),multiply(d,d));
  const C = add(multiply(e,e),multiply(f,f));
  const q = add(multiply(a,c),multiply(b,d));
  const r = add(multiply(a,e),multiply(b,f));
  const v = add(multiply(c,e),multiply(d,f));
  const detAB = add(multiply(a,d),scale(multiply(b,c),-1));
  const detAC = add(multiply(a,f),scale(multiply(b,e),-1));
  const detBC = add(multiply(c,f),scale(multiply(d,e),-1));
  const g = add(multiply(A,B),scale(multiply(q,q),-1));
  const first = add(multiply(q,v),scale(multiply(B,r),-1));
  const second = add(multiply(q,r),scale(multiply(A,v),-1));
  const residuals = [
    add(multiply(detAB,detAB),multiply(q,q),scale(multiply(A,B),-1)),
    add(multiply(add(r,v),add(r,v)),multiply(add(detAC,detBC),add(detAC,detBC)),
      scale(multiply(add(A,B,scale(q,2)),C),-1)),
    add(multiply(g,e),multiply(first,a),multiply(second,c)),
    add(multiply(g,f),multiply(first,b),multiply(second,d))
  ];
  if (residuals.some(polynomial => polynomial.size)) throw Error('nonzero barycentric polynomial identity');
  return {variables:6,identities:residuals.length,residualTerms:residuals.map(p => p.size)};
}

function surroundingChecks() {
  const points = [[5n,0n],[-5n,0n],[0n,5n],[0n,-5n]];
  for (const a of [-1n,1n]) for (const b of [-1n,1n]) {
    points.push([3n*a,4n*b],[4n*a,3n*b]);
  }
  const dot = (a,b) => a[0]*b[0]+a[1]*b[1];
  let triples = 0;
  for (const A of points) for (const B of points) for (const C of points) {
    const q = dot(A,B),r = dot(A,C),v = dot(B,C);
    if (q >= 0n || r >= 0n || v >= 0n) continue;
    const weights = [q*v-25n*r,q*r-25n*v,625n-q*q];
    if (weights.some(weight => weight <= 0n)) throw Error('nonpositive Gram weights');
    for (let axis = 0; axis < 2; axis++) {
      if (weights[0]*A[axis]+weights[1]*B[axis]+weights[2]*C[axis]) {
        throw Error('nonzero weighted circle coordinate');
      }
    }
    triples++;
  }
  if (triples !== 24) throw Error('incomplete surrounding direction fixture');
  return {rationalCircleDirections:points.length,orderedSurroundingTriples:triples,failures:0};
}
function run(){return {polynomials:polynomialChecks(),surrounding:surroundingChecks()};}
module.exports={run};
if(require.main===module)console.log(JSON.stringify(run()));

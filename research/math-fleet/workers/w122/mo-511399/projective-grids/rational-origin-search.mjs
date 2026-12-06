import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {R,add,mul,sub,div,neg,cmp,sq,root,lcm} from './two-marked-family.mjs';

export function buildRationalPointPool(rootValues, coordinates, radius, extraCoordinates=[]) {
  const roots = rootValues.map(BigInt);
  const a2 = -roots.reduce((sum,x) => sum+x,0n);
  const a4 = roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2];
  const a6 = -roots[0]*roots[1]*roots[2];
  const parse = value => {
    const parts = String(value).split('/').map(BigInt);
    if (parts.length<1 || parts.length>2) throw Error('Expected a rational coordinate');
    return R(parts[0],parts.length===1 ? 1n : parts[1]);
  };
  const curve = x => add(add(mul(sq(x),x),mul(R(a2),sq(x))),add(mul(R(a4),x),R(a6)));
  const generators = coordinates.map(point => point.map(parse));
  const extras = extraCoordinates.map(point => point.map(parse));
  for (const [x,y] of [...generators,...extras]) {
    if (cmp(sq(y),curve(x))) throw Error('Source point identity');
  }
  function plus(P,Q) {
    if (!P) return Q;
    if (!Q) return P;
    const [x,y] = P;
    const [u,v] = Q;
    let slope;
    if (!cmp(x,u)) {
      if (cmp(y,v) || !y[0]) return null;
      slope = div(add(add(mul(R(3n),sq(x)),mul(R(2n*a2),x)),R(a4)),mul(R(2n),y));
    } else {
      slope = div(sub(y,v),sub(x,u));
    }
    const z = sub(sub(sub(sq(slope),R(a2)),x),u);
    return [z,sub(mul(slope,sub(x,z)),y)];
  }
  const points = new Map();
  function record(P) {
    if (!P) return;
    const [x,y] = P;
    if (cmp(sq(y),curve(x))) throw Error('Generated point identity');
    points.set(String(x),x);
    for (let i=0; i<3; i++) {
      const e = R(roots[i]);
      const denominator = sub(x,e);
      if (!denominator[0]) continue;
      const product = R((roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]));
      const translated = add(e,div(product,denominator));
      points.set(String(translated),translated);
    }
  }
  const multiples = generators.map(base => {
    const row = [null];
    for (let n=1; n<=radius; n++) row.push(plus(row[n-1],base));
    return row;
  });
  let words = 0;
  function visit(P,remaining,start) {
    if (P) { record(P); words++; }
    for (let i=start; i<generators.length; i++) {
      for (let n=1; n<=remaining; n++) {
        const Q = multiples[i][n];
        if (!Q) continue;
        visit(plus(P,Q),remaining-n,i+1);
        if (P) visit(plus(P,[Q[0],neg(Q[1])]),remaining-n,i+1);
      }
    }
  }
  for (const point of extras) record(point);
  visit(null,radius,0);
  const values = [...points.values()].sort(cmp);
  return {roots,values,words,generatorCount:generators.length,extraCount:extras.length};
}

export function searchRationalOriginCharts(rootValues,coordinates,radius,extraCoordinates=[]) {
  const {roots,values,words,generatorCount,extraCount} = buildRationalPointPool(rootValues,coordinates,radius,extraCoordinates);
  const largest = values.at(-1);
  const largestRoot = roots.reduce((a,b) => a>b ? a : b);
  const hits = [];
  let positiveOrigins = 0;
  let eligibleCharts = 0;
  let maximumInputs = 0;
  for (const origin of values) {
    const [u,v] = origin;
    if (u<=largestRoot*v) continue;
    positiveOrigins++;
    const distances = roots.map(e => u-e*v);
    const step = distances.reduce(lcm,1n);
    if (cmp(sub(largest,origin),R(step,v))<0) continue;
    eligibleCharts++;
    const coefficients = distances.map(d => step/d).sort((a,b) => a<b ? -1 : 1);
    const marks = [];
    for (const [p,w] of values) {
      if (v%w) continue;
      const numerator = p*v-u*w;
      const denominator = w*step;
      if (numerator<=0n || numerator%denominator) continue;
      const x = numerator/denominator;
      const product = coefficients.reduce((value,a) => value*(1n+a*x),1n);
      const y = root(product);
      if (y*y!==product) throw Error('Normalized square identity');
      marks.push([String(x),String(y)]);
    }
    maximumInputs = Math.max(maximumInputs,marks.length);
    if (marks.length>=2) hits.push({abc:coefficients.map(String),origin:origin.map(String),
      step:[String(step),String(v)],marks});
  }
  return {generators:generatorCount,radius,extraPoints:extraCount,words,
    rationalCoordinates:values.length,positiveOrigins,eligibleCharts,maximumInputs,hits};
}

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const [inputPath,radiusText='4'] = process.argv.slice(2);
  const radius = Number(radiusText);
  if (!inputPath || !Number.isSafeInteger(radius) || radius<1) {
    throw Error('Expected rank-result JSON and a positive integer radius');
  }
  const input = JSON.parse(readFileSync(inputPath,'utf8'));
  const results = [];
  for (const model of input.results) {
    if (!model.reduced?.length) {
      results.push({index:model.index,abc:model.abc,status:'rank-search-incomplete'});
      continue;
    }
    const [a,b,c] = model.abc.map(BigInt);
    const product = a*b*c;
    const extraPoints = [[0n,product]];
    for (const mark of model.marks) {
      const x = BigInt(Array.isArray(mark) ? mark[0] : mark);
      const square = (1n+a*x)*(1n+b*x)*(1n+c*x);
      const y = root(square);
      if (y*y!==square) throw Error('Constructed input identity');
      extraPoints.push([product*x,product*y]);
    }
    const search = searchRationalOriginCharts([-a*b,-a*c,-b*c],model.reduced,radius,extraPoints);
    results.push({index:model.index,abc:model.abc,rankInterval:[model.lower,model.upper],...search});
  }
  console.log(JSON.stringify({radius,results}));
}

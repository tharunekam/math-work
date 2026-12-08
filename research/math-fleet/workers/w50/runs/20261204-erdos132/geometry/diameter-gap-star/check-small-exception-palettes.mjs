// Exact exceptional-spoke check for the small even host sizes left by the gap proof.
// Coefficients belong to Z[z]/Phi_N(z), and paired pin equations use no division.
const cyclotomic = new Map([
  [9, [1,0,0,1,0,0,1]],
  [11, Array(11).fill(1)],
  [16, [1,0,0,0,0,0,0,0,1]],
  [20, [1,0,-1,0,1,0,-1,0,1]],
]);

function ring(order) {
  const phi = cyclotomic.get(order).map(BigInt);
  const degree = phi.length - 1;
  const zero = () => Array(degree).fill(0n);
  function reduce(coeffs) {
    const a = [...coeffs];
    for (let i = a.length - 1; i >= degree; --i) {
      const t = a[i];
      for (let j = 0; j < degree; ++j) a[i-degree+j] -= t*phi[j];
    }
    return a.slice(0, degree);
  }
  function times(x,y) {
    const a = Array(2*degree-1).fill(0n);
    for (let i=0; i<degree; ++i)
      for (let j=0; j<degree; ++j) a[i+j] += x[i]*y[j];
    return reduce(a);
  }
  const powers = [zero()];
  powers[0][0] = 1n;
  for (let i=1; i<=order; ++i) powers.push(reduce([0n,...powers[i-1]]));
  const plus = (x,y) => x.map((v,i) => v+y[i]);
  const minus = (x,y) => x.map((v,i) => v-y[i]);
  const eq = (x,y) => x.every((v,i) => v === y[i]);
  if (!eq(powers[order],powers[0])) throw Error('invalid power table');
  return {zero, times, plus, minus, eq, trace: j => plus(powers[j],powers[(order-j)%order])};
}

function check(order, shape, input, output, expected) {
  const {zero,times,plus,minus,eq,trace} = ring(order);
  const X = input.map(trace);
  const accepted = [];
  for (let skip=0; skip<output.length; ++skip) {
    const Y = output.filter((v,i) => i!==skip).map(trace);
    if (Y.length!==X.length) throw Error('wrong palette sizes');
    const P = minus(Y[0],Y[1]), Q = minus(X[0],X[1]);
    if (eq(Q,zero())) throw Error('identical cosine levels');
    const p2=times(P,P), q2=times(Q,Q), pq=times(P,Q);
    // rho=P/Q;  1+rho^2-rho*X_i = 2-Y_i.
    if (X.every((x,i) => eq(plus(minus(minus(p2,q2),times(pq,x)),times(q2,Y[i])),zero()))) {
      accepted.push([skip+1, eq(P,Q) ? '1' : eq(P,minus(zero(),Q)) ? '-1' : 'other']);
    }
  }
  if (JSON.stringify(accepted)!==JSON.stringify(expected)) throw Error(JSON.stringify({order,shape,accepted,expected}));
  return {order,shape,maps:output.length,accepted};
}

function smallPalettes() {
  const result = [];
  for (const s of [4,5]) {
    const ranks = Array.from({length:s}, (_,i) => i+1);
    result.push(check(4*s,'full even / paired axis',
      ranks.slice(0,-1).map(i=>2*i-1),ranks.map(i=>2*i),[]));
    result.push(check(2*s+1,'punctured odd / positive radial factor',
      ranks.slice(0,-1),ranks,[[s,'1']]));
    result.push(check(2*s+1,'punctured odd / negative radial factor',
      ranks.slice(1).reverse(),ranks,[]));
  }
  return result;
}

console.log(JSON.stringify(smallPalettes(),null,2));

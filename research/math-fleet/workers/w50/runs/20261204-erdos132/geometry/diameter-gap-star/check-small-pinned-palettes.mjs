// Exact low-order checks for the single-new-distance pinning theorem.
// Polynomials are represented by coefficients in ascending order.
function cyclotomicPolynomial(n, cache=new Map()) {
  if (cache.has(n)) return cache.get(n);
  let dividend=Array(n+1).fill(0n);
  dividend[0]=-1n;
  dividend[n]=1n;
  for (let d=1; d<n; ++d) if (n%d===0) {
    const divisor=cyclotomicPolynomial(d,cache), m=divisor.length-1;
    const quotient=Array(dividend.length-m).fill(0n);
    for (let i=dividend.length-1; i>=m; --i) {
      const lead=dividend[i]; quotient[i-m]=lead;
      for (let j=0; j<=m; ++j) dividend[i-m+j] -= lead*divisor[j];
    }
    if (dividend.some(x=>x!==0n)) throw Error('inexact cyclotomic division');
    dividend=quotient;
  }
  cache.set(n,dividend);
  return dividend;
}
function ring(order) {
  const phi = cyclotomicPolynomial(order);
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


function compare(order, rows, ranks) {
  const {zero,times,plus,minus,eq,trace} = ring(order);
  const Xall=rows.map(trace), Yall=ranks.map(trace);
  let tested=0;
  const solutions=new Set();
  for (let skipX=0; skipX<rows.length; ++skipX) {
    const X=Xall.filter((_,i)=>i!==skipX);
    const drops=X.length===ranks.length ? [-1] : ranks.map((_,i)=>i);
    for (const skipY of drops) {
      const Y=Yall.filter((_,i)=>i!==skipY);
      if (Y.length!==X.length) throw Error('unmatched ranks');
      ++tested;
      const P=minus(Y[0],Y[1]), Q=minus(X[0],X[1]);
      if (eq(Q,zero())) throw Error('repeated trace');
      const p2=times(P,P), q2=times(Q,Q), pq=times(P,Q);
      if (X.every((x,i)=>eq(plus(minus(minus(p2,q2),times(pq,x)),times(q2,Y[i])),zero()))) {
        solutions.add(eq(P,Q) ? '1' : eq(P,minus(zero(),Q)) ? '-1' : 'other');
      }
    }
  }
  return {tested, factors:[...solutions].sort()};
}

function smallPalettes() {
  const results=[];
  for(let s=4;s<=7;++s) {
    const ranks=Array.from({length:s},(_,i)=>i+1);
    const both=[0,...ranks];
    const specifications=[
      ['full even / vertex',2*s,both,ranks,['1']],
      ['full even / edge midpoint',4*s,ranks.map(i=>2*i-1),ranks.map(i=>2*i),[]],
      ['odd / fixed vertex present / positive',2*s+1,both,ranks,['1']],
      ['odd / fixed vertex present / negative',2*s+1,[...both].reverse(),ranks,[]],
      ['odd / fixed vertex absent / positive',2*s+1,ranks,ranks,['1']],
      ['odd / fixed vertex absent / negative',2*s+1,[...ranks].reverse(),ranks,[]],
    ];
    for (const [shape,order,rows,palette,expected] of specifications) {
      const {tested,factors}=compare(order,rows,palette);
      results.push({s,shape,order,tested,factors});
      if (JSON.stringify(factors)!==JSON.stringify(expected))
        throw Error(JSON.stringify({s,shape,order,tested,factors,expected}));
    }
  }
  return results;
}

console.log(JSON.stringify(smallPalettes(),null,2));

'use strict';

// Each pair contains lower and upper integer numerators, with common denominator scale.
function certifyLogarithms(bits) {
  const scale = 1n << BigInt(bits);
  const upperDivision = (a,b) => (a+b-1n)/b;
  const exact = n => [n*scale,n*scale];
  const add = (a,b) => [a[0]+b[0],a[1]+b[1]];
  const subtract = (a,b) => [a[0]-b[1],a[1]-b[0]];
  const times = (n,a) => [n*a[0],n*a[1]];
  function multiply(a,b) {
    if (a[0]<0n || b[0]<0n) throw Error('Expected nonnegative intervals');
    return [a[0]*b[0]/scale,upperDivision(a[1]*b[1],scale)];
  }
  function divide(a,b) {
    if (a[0]<0n || b[0]<=0n) throw Error('Expected positive divisor');
    return [a[0]*scale/b[1],upperDivision(a[1]*scale,b[0])];
  }
  function root(n) {
    const value=n*scale*scale;
    let cur=1n << BigInt(Math.ceil(value.toString(2).length/2));
    for (;;) {
      const next=(cur+value/cur)/2n;
      if (next>=cur) break;
      cur=next;
    }
    if (cur*cur>value || (cur+1n)**2n<=value) throw Error('Invalid root enclosure');
    return [cur,cur+1n];
  }
  function twiceAtanh(x) {
    if (x[0]<0n || x[1]>upperDivision(scale,3n)+2n) throw Error('Series domain');
    let sum=[0n,0n],term=x;
    const square=multiply(x,x);
    for (let j=0n;j<200n;j++) {
      const denominator=2n*j+1n;
      sum=add(sum,[term[0]/denominator,upperDivision(term[1],denominator)]);
      term=multiply(term,square);
    }
    // For the exact argument at most 1/3, the remaining log series is < 2^-384.
    return [2n*sum[0],2n*sum[1]+2n];
  }
  const logTwo=twiceAtanh([scale/3n,upperDivision(scale,3n)]);
  function log(value) {
    let n=0n;
    while (value[0]>=2n*scale) {
      value=[value[0]/2n,upperDivision(value[1],2n)];
      n++;
    }
    if (value[0]<scale || value[1]>2n*scale) throw Error('Log domain');
    const t=divide(subtract(value,exact(1n)),add(value,exact(1n)));
    return add(times(n,logTwo),twiceAtanh(t));
  }
  const alpha=add(exact(23n),times(4n,root(33n)));
  const beta=add(exact(3n),times(2n,root(2n)));
  const h0=add(exact(6n),root(33n));
  const eta=divide(multiply(times(2n,root(2n)),h0),exact(5n));
  const tau=divide(log(alpha),log(beta));
  const mu=divide(log(eta),log(beta));
  const p=614574333572831957337654n, q=282991508303501562574931n;
  const nearest=304010384394879402641995n;
  const abs=t=>t<0n?-t:t;
  const left=q*mu[0]-nearest*scale, right=q*mu[1]-nearest*scale;
  if (left*right<=0n || abs(left)>scale/2n || abs(right)>scale/2n) throw Error('Nearest integer');
  const distance=abs(left)<abs(right)?abs(left):abs(right);
  const e0=abs(q*tau[0]-p*scale),e1=abs(q*tau[1]-p*scale);
  const gap=distance-10n**22n*(e0>e1?e0:e1);
  if (16n*gap<=scale || 5n**36n<=32n*q) throw Error('Reduction bound');
  return {bits,lowerGapNumerator:String(gap),scale:String(scale)};
}

function findSmallSolutions(upper) {
  let x=6n,z=1n;
  const first=new Map();
  for (let j=0;j<=upper;j++) {
    if (x%6n===0n) first.set(String(x/6n),j);
    [x,z]=[23n*x+132n*z,4n*x+23n*z];
  }
  let v=1n,w=0n;
  const matches=[];
  for (let n=0;n<=upper;n++) {
    if ((5n*w+2n)%12n===0n) {
      const q=(5n*w+2n)/12n;
      if (q%4n===1n && first.has(String(q))) matches.push({j:first.get(String(q)),n,b:String((q-1n)/4n)});
    }
    [v,w]=[3n*v+4n*w,2n*v+3n*w];
  }
  return matches;
}

function verify() {
  const certificates=[certifyLogarithms(256),certifyLogarithms(384)];
  const matches=findSmallSolutions(36);
  if (matches.length!==1 || matches[0].j!==0 || matches[0].n!==1 || matches[0].b!=='0') throw Error('Unexpected solutions');
  return {heightLimit:String(10n**22n),certificates,upper:36,matches};
}

module.exports={verify};
if (require.main===module) console.log(JSON.stringify(verify(),null,2));

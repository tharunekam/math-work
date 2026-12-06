'use strict';

// Each prefix stores directed lower bounds for the elementary reciprocal
// coefficients, and exact low binary digits of the ordinary/exceptional moment.
function replayLargePair(p,q,R,heads,H) {
  const B=H+100, unit=1n<<BigInt(B);
  const lowBits=H+2, mask=(1n<<BigInt(lowBits))-1n;
  let lowDegree=0;
  while((lowDegree+1)*R+(lowDegree+1)*lowDegree/2 < lowBits) ++lowDegree;
  function parameters(order,capacity,d) {
    const decay=R+(BigInt(order).toString(2).length-1)-1;
    const J=Math.min(capacity,Math.ceil((B+3)/decay));
    const err=BigInt(3*(H+1)*(J+1)+2);
    const coefficients=[1n];
    for(let k=1;k<=lowDegree;k++)coefficients.push((coefficients[k-1]*BigInt(d+k-1))&mask);
    return {order,capacity,J,err,coefficients};
  }
  const ordinary=parameters(p,p,1), exceptional=parameters(q,q-2,3);
  function initial(){return {n:0,positive:[1n],reciprocal:[unit],low:1n,total:unit}}
  function insert(st,e,k) {
    const sh=BigInt(e),positive=st.positive.slice(),reciprocal=st.reciprocal.slice();
    let low=st.low,total=st.total;
    for(let j=Math.min(positive.length,lowDegree);j>=1;--j) {
      const change=(positive[j-1]<<sh)&mask;
      positive[j]=((positive[j]||0n)+change)&mask;
      low=(low+k.coefficients[j]*change)&mask;
    }
    for(let j=Math.min(reciprocal.length,k.J);j>=1;--j) {
      const change=(reciprocal[j-1]>>sh)/BigInt(k.order-j+1);
      reciprocal[j]=(reciprocal[j]||0n)+change;
      total+=change;
    }
    while(positive.length>1&&positive.at(-1)===0n)positive.pop();
    while(reciprocal.length>1&&reciprocal.at(-1)===0n)reciprocal.pop();
    return {n:st.n+1,positive,reciprocal,low,total};
  }
  function high(st,k,width) {
    let upper=st.total+k.err;
    if(st.n===k.capacity)return upper;
    let slope=k.err;
    for(let j=0;j<st.reciprocal.length;j++) {
      const den=BigInt(k.order-j);
      slope+=(st.reciprocal[j]+den-1n)/den;
    }
    return upper+(4n*slope+width-1n)/width;
  }
  const [pl,pu]=heads[p].map(BigInt),[ql,qu]=heads[q].map(BigInt);
  let frontier=[[insert(initial(),R,ordinary),insert(initial(),R,exceptional)]];
  const stages=[];
  let nodes=0,maxWidth=0;
  for(let h=R;h<=H&&frontier.length;h++) {
    const width=(1n<<BigInt(h+2))-1n, next=[];
    let discarded=0;
    for(const [S,T] of frontier) {
      ++nodes;
      if(pl*S.total>qu*high(T,exceptional,width)||
         ql*T.total>pu*high(S,ordinary,width)){++discarded;continue}
      const delta=(T.low-S.low)&mask;
      const boundary=1n<<BigInt(h+1);
      if(delta%(boundary)!==0n)throw Error('Incompatible prefix');
      const mismatch=(delta&boundary)?1:0;
      for(let t=0;t<=1;t++){
        const s=t^mismatch;
        if((s&&S.n===p)||(t&&T.n===q-2))continue;
        next.push([s?insert(S,h+1,ordinary):S,t?insert(T,h+1,exceptional):T]);
      }
    }
    stages.push([h,frontier.length,discarded,next.length]);
    maxWidth=Math.max(maxWidth,frontier.length);
    frontier=next;
    if(frontier.length>5000)throw Error('Frontier exceeds budget');
  }
  return {ordinary:p,exceptional:q-2,minimum_exponent:R,precision:B,nodes,maxWidth,
    remaining:frontier.length,stages};
}
function exactFactorialHeads(orders,bits) {
  const wanted=[...new Set(orders)].sort((a,b)=>a-b);
  let lower=1n<<BigInt(bits),upper=lower;
  let previous=0;
  const result={};
  for(const end of wanted) {
    while(previous<end) {
      const stop=Math.min(end,previous+256);
      let product=1n;
      for(let i=previous+1;i<=stop;i++)product*=BigInt(i);
      lower*=product;
      upper*=product;
      const shift=BigInt(lower.toString(2).length-1-bits);
      const divisor=1n<<shift;
      lower>>=shift;
      upper=(upper+divisor-1n)>>shift;
      previous=stop;
    }
    result[end]=[String(lower),String(upper)];
  }
  return result;
}

module.exports={replayLargePair,exactFactorialHeads};

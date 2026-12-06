"use strict";
const assert = require("node:assert/strict");
function choose(n,k) {
  if(k<0 || k>n) return 0;
  let v=1;
  for(let j=1;j<=k;j++) v=v*(n-j+1)/j;
  return v;
}
function pop(x) { let a=0;while(x){x&=x-1;a++;}return a; }
const result={countLaws:0,conditionalSwaps:0,shiftInequalities:0,geometricProducts:0,conditionalBitTests:0,census:[]};
for(let A=1;A<=7;A++)for(let B=1;B<=7;B++)for(let C=1;C<=7;C++){
  const M=A+B+C,d=Math.min(A,B,C);
  for(let t=Math.ceil(M/3);t<=Math.floor(2*M/3);t++){
    result.countLaws++;
    const total=choose(M,t),stride=M+4, mass=new Map;
    for(let a=0;a<=A;a++)for(let b=0;b<=B;b++){
      const c=t-a-b;
      const count=choose(A,a)*choose(B,b)*choose(C,c);
      if(count) mass.set(a*stride+a+b,{a,b,c,count});
    }
    assert.equal([...mass.values()].reduce((z,q)=>z+q.count,0),total);
    for(const [s,o,first,second] of [[1,0,B,C],[stride,1,A,B]]) {
      const pos=new Map,neg=new Map;
      let sum=0,cond=0;
      for(const [i,q] of mass){
        const firstOn=o?q.a:q.b,secondOn=o?q.b:q.c;
        const p=q.count*firstOn*(second-secondOn),m=q.count*(first-firstOn)*secondOn;
        pos.set(i,p);neg.set(i,m);sum+=p;cond+=m;
      }
      assert.equal(sum,cond);
      const keys=new Set([...mass.keys(),...[...mass.keys()].map(k=>k+s)]);
      let shifted=0,variation=0;
      for(const k of keys){
        assert.equal(pos.get(k)||0,neg.get(k-s)||0); result.conditionalSwaps++;
        const a=mass.get(k)?.count||0,b=mass.get(k-s)?.count||0;
        shifted+=Math.abs(a-b);
        variation+=Math.abs((pos.get(k)||0)*total-a*sum)
          +Math.abs((neg.get(k-s)||0)*total-b*sum);
      }
      assert.ok(shifted*sum<=variation);
      assert.ok(BigInt(shifted)**2n*BigInt(d)<=324n*BigInt(total)**2n);
      result.shiftInequalities++;
    }
    // Every pair of independently chosen typical counts is jointly attainable.
    for(let k=0;k<=M;k++)if(8*Math.abs(k*M-t*A)<=d*M)
      for(let l=0;l<=M;l++)if(8*Math.abs(l*M-t*(A+B))<=d*M){
        assert.ok(mass.has(k*stride+l)); result.geometricProducts++;
      }
  }
}
for(let lower=0;lower<=1;lower++)for(let matched=0;matched<=1;matched++)
  for(let actual=0;actual<=1;actual++){
    const h=+(lower+matched===0),e=+(lower+actual===0);
    assert.ok(2*e<=1+h+matched-actual);result.conditionalBitTests++;
  }
for(let n=2;n<=4;n++){
  let cells=0;
  const table=Array.from({length:n},(_,i)=>Array.from({length:i+1},()=>Array.from({length:n-i},()=>cells++)));
  const N=2**n, weights=Array(cells).fill(0), squares=[];
  function cell(x,i){return table[i][pop(x&((1<<i)-1))][pop(x>>>(i+1))];}
  for(let x=0;x<N;x++)for(let i=0;i<n;i++)if(!(x&(1<<i))){
    weights[cell(x,i)]++;
    for(let j=i+1;j<n;j++)if(!(x&(1<<j))){
      const ids=[cell(x,i),cell(x,j),cell(x^(1<<i),j),cell(x^(1<<j),i)];
      assert.equal(new Set(ids).size,4);squares.push(ids.reduce((a,b)=>a|(1<<b),0));
    }
  }
  let edgeCount=0,last=0,free=0,max=-Infinity,attaining=0;
  for(let a=0;a<2**cells;a++){
    const mask=a^(a>>>1);
    if(a){
      const bit=mask^last,idx=31-Math.clz32(bit);
      edgeCount+=(mask&bit?1:-1)*weights[idx];
    }
    last=mask;
    let vacant=0,bad=false;
    for(const s of squares){
      const q=mask&s;
      if(q===s){bad=true;break;}
      if(q===0)vacant++;
    }
    if(bad)continue;
    free++;
    const numerator=(n-1)*edgeCount+2*vacant;
    if(numerator>max){max=numerator;attaining=0;}
    if(numerator===max)attaining++;
  }
  result.census.push({n,independentCells:cells,tables:2**cells,squareFree:free,
    maxPriceNumerator:max,maxPriceDenominator:2*squares.length,attaining});
}
process.stdout.write(JSON.stringify(result,null,2)+"\n");

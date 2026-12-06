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
// Exact finite analogues of the monotone separation and threshold cut argument.
result.weightedCutTables=0;
result.weightedCuts=0;
for(let n=1;n<=5;n++){
  const cap=h=>Math.max(0,3-h);
  for(let code=0;code<4**(2*n);code++){
    const a=[],b=[];let bits=code;
    for(let j=0;j<n;j++){a.push(bits%4);bits=Math.floor(bits/4);b.push(bits%4);bits=Math.floor(bits/4);}
    let valid=true;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)
      if(Math.min(a[i],b[j])>cap(j-i-1))valid=false;
    if(!valid)continue;
    const K=Array.from({length:n},(_,i)=>cap(i)).reduce((s,v)=>s+v,0);
    let crossing=false;
    for(let c=0;c<=n;c++){
      const left=a.slice(0,c).reduce((s,v)=>s+v,0),right=b.slice(c).reduce((s,v)=>s+v,0);
      assert.ok(Math.min(left,right)<=K);
      if(!crossing&&left>=right){assert.ok(left-right<=6);assert.ok(left+right<=2*K+6);crossing=true;}
      result.weightedCuts++;
    }
    assert.ok(crossing);result.weightedCutTables++;
  }
}
// Hypergeometric adjacent-block identity. Conditioning on the transferred
// bit cancels the common zero-bit term, leaving an exact first difference.
result.adjacentBlockCountIdentities=0;
for(let M=2;M<=17;M++)for(let a=0;a<M;a++)for(let t=1;t<=M;t++)for(let k=0;k<=M;k++){
  const layer=(b,j)=>choose(b,j)*choose(M-b,t-j);
  const marked=j=>choose(a,j)*choose(M-1-a,t-1-j);
  assert.equal(layer(a+1,k)-layer(a,k),marked(k-1)-marked(k));
  result.adjacentBlockCountIdentities++;
}
// Pairwise dependent rounding on the half-integral grid: every leaf has
// the specified exact cardinality; first moments, pair domination and the
// exact total ordered-pair deficit are verified against leaf counts.
result.roundedMarginalVectors=0;result.roundedPairProducts=0;
for(let n=2;n<=7;n++)for(let code=0;code<3**n;code++){
  const start=[];let z=code,tot=0;
  for(let i=0;i<n;i++){start.push(z%3);tot+=z%3;z=Math.floor(z/3);}
  if(tot%2||tot<4)continue;
  const rows=[];
  function leaves(y){
    const i=y.indexOf(1);
    if(i<0){assert.equal(y.reduce((s,v)=>s+v,0),tot);rows.push(y);return;}
    const j=y.indexOf(1,i+1);assert.ok(j>i);
    for(const v of [0,2]){const a=y.slice();a[i]=v;a[j]=2-v;leaves(a);}
  }
  leaves(start);
  let deficit=0;
  for(let i=0;i<n;i++){
    assert.equal(rows.reduce((s,y)=>s+y[i],0),start[i]*rows.length);
    for(let j=0;j<n;j++)if(j!==i){
      const d=rows.length*start[i]*start[j]-rows.reduce((s,y)=>s+y[i]*y[j],0);
      assert.ok(d>=0);deficit+=d;result.roundedPairProducts++;
    }
  }
  assert.equal(deficit,rows.length*(2*tot-start.reduce((s,v)=>s+v*v,0)));
  result.roundedMarginalVectors++;
}
// The marked interval counts determine all sampled rows. Independently
// read the conditional first moment back from the two unmarked layers.
result.markedIntervalDegree={graphs:0,fibers:0,blockReadbacks:0,markedProductChecks:0};
function testMarkedIntervals(n,table,tagMasks){
  const N=2**n,full=N-1;
  function edge(x,i){
    const low=(1<<i)-1;
    return table(i,pop(x&low),pop(x&(full^((low<<1)+1))));
  }
  for(const J of tagMasks){
    const blocks=[],chosen=[];
    for(let i=0;i<n;){
      if((J>>i)&1){chosen.push(i++);continue;}
      const start=i;let mask=0;
      while(i<n&&!((J>>i)&1))mask|=1<<i++;
      blocks.push({start,end:i,mask});
    }
    const fibers=new Map;
    for(let x=0;x<N;x++){
      const counts=blocks.map(b=>pop(x&b.mask)),key=[x&J,...counts].join(",");
      const rows=chosen.map(i=>edge(x,i)).join("");
      if(!fibers.has(key))fibers.set(key,{root:x,counts,rows,count:0,sums:blocks.map(()=>0)});
      const rec=fibers.get(key);
      assert.equal(rows,rec.rows);result.markedIntervalDegree.markedProductChecks++;
      rec.count++;
      for(let j=0;j<blocks.length;j++)for(let i=blocks[j].start;i<blocks[j].end;i++)
        rec.sums[j]+=edge(x,i);
    }
    for(const rec of fibers.values()){
      result.markedIntervalDegree.fibers++;
      for(let j=0;j<blocks.length;j++){
        const b=blocks[j],l=b.end-b.start,t=rec.counts[j];let sum=0;
        for(let i=b.start;i<b.end;i++){
          const sub=b.mask^(1<<i);
          for(let y=sub;;y=(y-1)&sub){
            const d=pop(y);
            if(d===t||d===t-1)sum+=edge((rec.root&~b.mask)|y,i);
            if(!y)break;
          }
        }
        assert.equal(rec.sums[j]*choose(l,t),rec.count*sum);
        result.markedIntervalDegree.blockReadbacks++;
      }
    }
  }
  result.markedIntervalDegree.graphs++;
}
for(let mask=0;mask<1024;mask++){
  const offsets=[0,3,7],n=3,tagMasks=Array.from({length:8},(_,j)=>j);
  const value=(i,a,b)=>(mask>>(offsets[i]+a*(n-i)+b))&1;
  let good=true;
  for(let x=0;x<8;x++)for(let i=0;i<3;i++)for(let j=i+1;j<3;j++){
    const f=(y,h)=>value(h,pop(y&((1<<h)-1)),pop(y>>(h+1)));
    if(f(x,i)&&f(x^(1<<j),i)&&f(x,j)&&f(x^(1<<i),j))good=false;
  }
  if(good)testMarkedIntervals(3,value,tagMasks);
}
for(const n of [5,7])for(let seed=0;seed<3;seed++){
  // Every later row flips or vanishes when its earlier count increases.
  const tab=(i,a,b)=>((a+i+seed)%2===0 && ((3*b+5*i+seed)%7<4))?1:0;
  testMarkedIntervals(n,tab,Array.from({length:2**n},(_,j)=>j));
}
process.stdout.write(JSON.stringify(result,null,2)+"\n");

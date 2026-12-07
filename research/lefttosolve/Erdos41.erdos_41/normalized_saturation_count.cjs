'use strict';

// All form values and all directly enumerated h-sums use exact signed integers.
function runNormalizedSaturationCheck() {
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  function choose(n,j) {
    if(j<0||j>n)return 0;
    let v=1;
    for(let i=1;i<=j;i++)v=v*(n-i+1)/i;
    return v;
  }
  function coprimeSubsets(h,j) {
    let count=0;
    function visit(k,taken,g) {
      if(taken===j){if(g===1)++count;return;}
      for(let i=k;i<=h-j+taken+1;i++)visit(i+1,taken+1,gcd(g,i));
    }
    visit(1,0,0);
    return count;
  }
  function predicted(h,m) {
    let all=0,twiceLoss=0;
    for(let j=1;j<=h;j++) {
      all+=coprimeSubsets(h,j)*choose(m,j)*choose(m+j-1,j-1);
      if(j<h)twiceLoss+=coprimeSubsets(h,j+1)*choose(m-1,j)*choose(m+j-1,j);
    }
    if(twiceLoss%2!==0)throw Error('nonintegral loss');
    return {all,loss:twiceLoss/2,survive:all-twiceLoss/2};
  }
  function bh(row,h) {
    const seen=new Set();
    function walk(start,remaining,sum) {
      if(remaining===0) {
        if(seen.has(sum))return false;
        seen.add(sum);
        return true;
      }
      for(let i=start;i<row.length;i++)if(!walk(i,remaining-1,sum+row[i]))return false;
      return true;
    }
    return walk(0,h,0n);
  }
  const cases=[],smallRows=[];
  for(let h=1;h<=6;h++)for(let m=1;m<=(h===6?6:7);m++) {
    let d=1;
    for(let i=1;i<=h;i++)d=d*i/gcd(d,i);
    const D=BigInt(d),B=BigInt(4*d*h+3),T=D*BigInt(4*h*d+1)*B**BigInt(m+1);
    const row=[0n];
    for(let i=1;i<m;i++)row.push(T+D*B**BigInt(i-1));
    if(!bh(row,h))throw Error('extremal row fails h-sum injection');
    const seen=new Set(),pred=predicted(h,m);
    let primitive=0,survive=0,reflectionLoss=0,fixedLayer=0,independentExtensions=0;
    function visit(index,plus,minus,g,numer,first) {
      if(index===m) {
        if(plus<=minus||g!==1)return;
        const k=plus-minus;
        if(numer%BigInt(k)!==0n)throw Error('nonintegral');
        const value=numer/BigInt(k);
        if(seen.has(value))throw Error('two different primitive forms share an output');
        seen.add(value);
        primitive++;
        if(first>k)reflectionLoss++;
        if(first===k)fixedLayer++;
        if(value>=0n) {
          survive++;
          if(h<=4&&m<=4&&!row.includes(value)) {
            if(bh(row.concat([value]),h))throw Error('predicted exclusion admits fixed-order extension');
            independentExtensions++;
          }
        }
        return;
      }
      for(let c=-(h-1-minus);c<=h-plus;c++) {
        visit(index+1,plus+Math.max(c,0),minus+Math.max(-c,0),
          gcd(g,Math.abs(c)),numer+BigInt(c)*row[index],index===0?c:first);
      }
    }
    visit(0,0,0,0,0n,0);
    if(primitive!==pred.all||survive!==pred.survive||
       2*(pred.loss-reflectionLoss)!==fixedLayer-1)throw Error('reflection or cardinality mismatch');
    cases.push({h,m,primitive,nonnegative:survive,loss:pred.loss,independentExtensions});
  }
  // Independently enumerate arbitrary small normalized rows and all x in the
  // complete range [0,h*max(row)] of nonnegative primitive obstruction values.
  for(let h=1;h<=4;h++)for(let m=1;m<=5;m++) {
    let tested=0,largest=0;
    const row=[0n],fine=predicted(h,m);
    function rows(next) {
      if(row.length===m) {
        if(!bh(row,h))return;
        const limit=Number(row.at(-1))*h;
        let actual=0;
        for(let y=0;y<=limit;y++) {
          const x=BigInt(y);
          if(row.includes(x)||!bh(row.concat([x]),h))actual++;
        }
        if(actual>fine.survive)throw Error('arbitrary row exceeds proved bound');
        largest=Math.max(largest,actual);
        tested++;
        return;
      }
      for(let y=next;y<=16-m+row.length+1;y++) {
        row.push(BigInt(y));
        rows(y+1);
        row.pop();
      }
    }
    rows(1);
    smallRows.push({h,m,tested,largestObserved:largest,theoremBound:fine.survive});
  }
  return {status:'PASS',cases,smallRows};
}

if(require.main===module) console.log(JSON.stringify(runNormalizedSaturationCheck(),null,2));
module.exports={runNormalizedSaturationCheck};

'use strict';
function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
// Each step multiplies by c^k to pass from c^T_k to c^T_(k+1).
function prefix(c,m,seen,tag){
  const base=(c%m+m)%m;
  let value=2%m,power=base,k=1;
  while(seen[value]!==tag){
    seen[value]=tag;value=value*power%m;power=power*base%m;k++;
  }
  return k-1;
}
function records(c,limit){
  if(!Number.isSafeInteger(c)||!Number.isSafeInteger(limit)||limit<1||limit>10000000)throw Error('integer bounds');
  const seen=new Int32Array(limit),out=[];let best=0;
  for(let m=1;m<=limit;m++){
    const n=prefix(c,m,seen,m);
    if(n>best){out.push({m,from:best+1,to:n,prime:prime(m)});best=n;}
  }
  return out;
}
function find(lo,hi,modulusLimit){
  let candidates=[],orders=0,through=Infinity;
  for(let c=lo;c<=hi;c++){
    const r=(c%8+8)%8;if(r!==3&&r!==5)continue;
    const seq=records(c,modulusLimit);orders+=seq.length;through=Math.min(through,seq[seq.length-1].to);
    for(const h of seq)if(!h.prime&&h.to>=Math.abs(c))candidates.push({c,n:Math.max(Math.abs(c),h.from),m:h.m,from:h.from,to:h.to});
  }
  return {bases:[lo,hi],modulusLimit,recordIntervals:orders,throughEveryBase:through,candidates};
}
module.exports={prime,prefix,records,find};
if(require.main===module)console.log(JSON.stringify(find(...process.argv.slice(2).map(Number)),null,2));

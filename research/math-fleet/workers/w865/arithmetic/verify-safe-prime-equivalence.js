'use strict';
const {records,find}=require('./modulus-records');
function collisionFormula(t){
  let best=Infinity;
  for(let d=1;d*d<=t;d++)if(t%d===0)for(let o of [d,t/d])if(o%2)best=Math.min(best,(o+2*t/o-1)/2);
  return best;
}
function check(){
  const maxT=10000,seen=new Int32Array(maxT);
  for(let t=1;t<=maxT;t++){
    let v=0,k=1;
    while(seen[v]!==t){seen[v]=t;v=(v+k)%t;k++;}
    if(k-1!==collisionFormula(t))throw Error('triangular formula '+t);
  }
  const limit=100000,composite=new Uint8Array(limit+1);
  for(let i=2;i*i<=limit;i++)if(!composite[i])for(let j=i*i;j<=limit;j+=i)composite[j]=1;
  const exceptions=[];
  for(let p=5;p<=limit;p++)if(!composite[p]){
    const q=(p-1)/2;
    if(!composite[q])exceptions.push({p,cap:(p+1)/4});
    if(((p-1)&(p-2))===0)exceptions.push({p,cap:p-1});
  }
  const seq=records(3,limit);
  let count=0;
  for(const h of seq){for(let n=Math.max(1024,h.from);n<=h.to;n++){
    const first=exceptions.find(x=>x.cap>=n)?.p||Infinity;
    if(first<5*n-10 ? h.m!==first : h.m<5*n-10)throw Error('least modulus rule '+n);
    count++;
  }}
  const base=find(-1023,1023,8193);
  if(base.candidates.length||base.throughEveryBase<1023)throw Error('bounded signed bases');
  return {checkedTriangularOrders:maxT,fixedBaseParameters:count,moduliThrough:limit,maximumN:seq[seq.length-1].to,allSignedBaseSmallSearch:base,officialRootVerdict:null};
}
module.exports={collisionFormula,check};
if(require.main===module)console.log(JSON.stringify(check(),null,2));

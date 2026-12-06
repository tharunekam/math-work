"use strict";

// One odd-weight positive denominator and eight negative denominators.
// A negative exponent k*d has its prescribed two-adic valuation t.
// A pure two-power order 2^(t+1) separates all eight denominator root sets.
function minimalAssignments() {
  function val(k){let v=0;while(k%2===0){v++;k/=2;}return v;}
  const cases=[];let least=Infinity;
  for(const pos of [1,3,5,7,9]) {
    const d=Array(9).fill(1),left=Array.from({length:9},(_,j)=>j+1).filter(k=>k!==pos);
    function perm(t,rows,cost){
      if(cost>least)return;
      if(!rows.length){
        if(cost<least){least=cost;cases.length=0;}
        cases.push({positive:pos,d:[...d]});return;
      }
      for(const k of rows){
        const v=val(k);if(v>t)continue;
        d[k-1]=2**(t-v);
        perm(t+1,rows.filter(q=>q!==k),cost+d[k-1]-1);
      }
    }
    perm(0,left,0);
  }
  return {least,cases};
}

function search(profile,N,cap=300000) {
  const {positive,d}=profile,rows=d.map(()=>Array(N+1).fill(0));
  const part=Array.from({length:10},()=>Array(N+1).fill(0));
  rows.forEach(a=>a[0]=1);part.forEach(a=>a[0]=1);
  const count=Array(N+1).fill(0),bits=[];
  let visits=0,complete=true,example=null;
  function layer(n){
    if(++visits>cap){complete=false;return;}
    const drift=Array(9).fill(0),free=[];
    for(let k=1;k<=9;k++){
      const a=rows[k-1],len=d[k-1];
      for(let j=1;k*j<n;j++)drift[k-1]+=a[j]*part[k-1][n-k*j];
      if(n%k===0){const j=n/k;
        if(j<len)free.push(k);else {
          a[j]=a[j%len]*((positive!==k && Math.floor(j/len)%2)?-1:1);
          drift[k-1]+=a[j];
        }
      }
    }
    const residual=drift.reduce((x,y)=>x+y,0);
    for(let mask=0; mask<2**free.length;mask++){
      let sum=residual;
      for(let i=0;i<free.length;i++)sum+=(mask>>i&1)?-1:1;
      if(Math.abs(sum)>1)continue;
      free.forEach((k,i)=>{rows[k-1][n/k]=(mask>>i&1)?-1:1;});
      let v=0;
      for(let k=1;k<=9;k++){
        v+=drift[k-1];
        if(n%k===0 && n/k<d[k-1])v+=rows[k-1][n/k];
        part[k][n]=v;
      }
      count[n]++;
      if(n===N){
        if(!example)example=rows.map((a,i)=>a.slice(0,Math.min(d[i],Math.floor(N/(i+1))+1)));
      }else layer(n+1);
      if(!complete)return;
    }
  }
  layer(1);
  return {profile,N,cap,complete,visits,max:count.findLastIndex(n=>n>0),counts:count,example};
}
module.exports={minimalAssignments,search};

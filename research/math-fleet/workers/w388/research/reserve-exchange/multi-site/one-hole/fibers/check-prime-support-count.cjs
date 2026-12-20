'use strict';
/* Check the finite support/all-multiplicity count two ways, using exact integers. */
const assert = require('node:assert/strict');
function main(){
  const bound=9699690;
  const omega=new Uint8Array(bound);
  const squareFree=new Uint8Array(bound).fill(1), primes=[];
  for(let p=2;p<bound;p++)if(!omega[p]){
    if(p<=400)primes.push(p);
    for(let n=p;n<bound;n+=p)omega[n]++;
    for(let n=p*p;n<bound;n+=p*p)squareFree[n]=0;
  }
  const terms=[], published=[1,4,12,32,101,264,715,1624];
  let primorial=1;
  for(let rank=0;rank<=7;rank++){
    const end=primorial*primes[rank];let all=0,squarefree=0;
    for(let j=primorial;j<end;j++)if(omega[j]===rank){all++;squarefree+=squareFree[j]}
    const counts=[0,0],seen=new Set();
    function enumerate(i,remaining,n,sq){
      if(!remaining){assert(!seen.has(n));seen.add(n);counts[0]++;counts[1]+=Number(sq);return}
      for(let j=i;j+remaining<=primes.length;j++){
        let minimum=n;for(let t=j;t<j+remaining;t++)minimum*=primes[t];
        if(minimum>=end)break;
        for(let v=n*primes[j],e=1;v<end;v*=primes[j],e++)
          enumerate(j+1,remaining-1,v,sq&&e===1);
      }
    }
    enumerate(0,rank,1,true);
    assert.deepEqual(counts,[all,squarefree]);assert.equal(all,published[rank]);terms.push({rank,strictBound:end,squarefree,all});
    primorial=end;
  }
  const a=Math.PI/Math.sqrt(6), n=20000,du=24/n;
  let exponent=0,budget=0;
  for(let j=0;j<n;j++){
    const u=(j+.5)*du,f=1/(1+Math.exp(a*u));
    budget+=2*u*f*du;exponent-=2*(f*Math.log(f)+(1-f)*Math.log1p(-f))*du;
  }
  assert(Math.abs(budget-1)<1e-6);assert(Math.abs(exponent-Math.PI*Math.sqrt(2/3))<1e-6);
  return {terms,midpointGrid:{range:24,subintervals:n,budget,entropy:exponent},scope:'Finite exact agreement verifies the counting convention; numerical integral agrees with the analytic evaluation.'};
}
if(require.main===module)console.log(JSON.stringify(main(),null,2));
module.exports={main};

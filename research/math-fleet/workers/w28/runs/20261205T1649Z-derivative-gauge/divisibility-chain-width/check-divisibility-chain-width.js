'use strict';

// Rational comparisons on genuine supplying parents, plus a finite width check.
function runChainCheck(){
  const ensure=(v,s)=>{if(!v)throw Error(s);};
  function isPrime(v){if(v<2)return false;for(let d=2;d*d<=v;d++)if(v%d===0)return false;return true;}
  const pset=[2n,3n,5n,7n,11n,13n,17n,19n,23n,29n];
  const labels=[{A:1n,F:1n,top:1n,mask:0}];
  for(const p of pset){const h=labels.length;for(let i=0;i<h;i++){const A=labels[i];labels.push({A:A.A*p,F:A.F*(p-1n),top:p,mask:h|i});}}
  const counts={supplyingParents:0,orderedDivisibilityPairs:0,multipleNewFactors:0,
    pairsWithSmallerNewPrimeThanOldTop:0,exactGrowthComparisons:0,
    antichainMatchingChecks:0,constructedLongChain:0};
  function decorate(v,a,b){let E=b*v.F-a*v.A;if(E<=0n)return null;
    const Q=b*v.F,T=b*v.A;
    const start=Number(Q/E+1n)>Number(v.top+1n)?Number(Q/E+1n):Number(v.top+1n);
    for(let h=start;h<=Number((Q+T)/E)&&h<300000;h++)if(isPrime(h))return {...v,Q,T,E,p:BigInt(h)};
    return null;
  }
  function compare(A,B,a,b,newPrimes){
    ensure(B.A!==A.A && B.A%A.A===0n,'strict divisibility');
    for(const r of newPrimes){
      ensure(r*A.E>A.Q,'new prime must exceed earlier Q');
      ensure(r<=B.top && r<B.p,'new prime below actual supplying prime');
      ensure(r*B.E*a<=(a+b)*B.Q,'new prime bounded above by later scaled Q');
      ensure((A.F*B.A-B.F*A.A)*r>=A.F*B.A,'actual drop at least R_A/r');
      if(r<A.top)counts.pairsWithSmallerNewPrimeThanOldTop++;
    }
    ensure(B.Q*A.E>A.Q*B.E,'Q increases');
    if(A.Q>=2n*A.E&&B.Q>=2n*B.E){
       ensure(4n*(a+b)*B.Q*A.E>=(4n*(a+b)+a)*A.Q*B.E,'Q growth factor for Q>=2');counts.exactGrowthComparisons++;
    }
    counts.orderedDivisibilityPairs++;if(newPrimes.length>1)counts.multipleNewFactors++;
  }
  function testWidth(arr){
    const n=arr.length;if(n<4)return;
    const masks=arr.map(x=>x.mask);
    let best=0;for(let s=1;s<(1<<n);s++){let ids=[],ok=true;for(let i=0;i<n&&ok;i++)if(s&(1<<i)){for(const j of ids){if((masks[i]&masks[j])===masks[i]||(masks[i]&masks[j])===masks[j]){ok=false;break;}}ids.push(i);}if(ok&&ids.length>best)best=ids.length;}
    const right=Array(n).fill(-1);
    function augment(i,seen){for(let j=0;j<n;j++)if(i!==j&&(masks[i]&masks[j])===masks[i]&&!seen[j]){
      seen[j]=true;if(right[j]===-1||augment(right[j],seen)){right[j]=i;return true;}
    }return false;}
    let matching=0;for(let i=0;i<n;i++)if(augment(i,Array(n).fill(false)))matching++;
    ensure(best===n-matching,'Dilworth width and matching chain cover');
    counts.antichainMatchingChecks++;
  }
  for(const [a,b] of [[3n,4n],[5n,8n],[2n,3n],[7n,15n],[4n,11n],[7n,23n],[7n,8n],[11n,32n],[49n,50n]]){
    const pool=labels.map(v=>decorate(v,a,b)).filter(Boolean);
    counts.supplyingParents+=pool.length;
    for(const A of pool)for(const B of pool)if(A.mask!==B.mask&&(A.mask&B.mask)===A.mask){
      compare(A,B,a,b,pset.filter((p,i)=>((B.mask^A.mask)&(1<<i))!==0));}
    for(let start=0;start<pool.length;start+=11)testWidth(pool.slice(start,start+11));
  }
  const a=49n,b=50n;
  let old=decorate({A:1n,F:1n,mask:0,top:1n},a,b);let plen=1;
  for(let i=0;i<7;i++){
    let t=Number(2n*old.Q/old.E)+1;while(!isPrime(t))t++;
    const r=BigInt(t),next=decorate({A:old.A*r,F:old.F*(r-1n),top:r,mask:0},a,b);
    ensure(next!==null,'genuine successor available on long chain');compare(old,next,a,b,[r]);old=next;plen++;
  }
  counts.constructedLongChain=plen;
  for(const [k,v]of Object.entries(counts))ensure(v>0,'nonempty control '+k);
  return counts;
}
console.log(JSON.stringify(runChainCheck(),null,2));

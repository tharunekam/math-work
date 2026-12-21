function vaughanCensus(){
  const M=1000000,A=24,composite=new Uint8Array(M+1);
  for(let i=2;i*i<=M;i++)if(!composite[i])for(let x=i*i;x<=M;x+=i)composite[x]=1;
  const gcd=(u,v)=>v?gcd(v,u%v):u;
  function inv(s,p){let a=p,b=s,x=0,y=1;while(b){const k=Math.floor(a/b);[a,b]=[b,a%b];[x,y]=[y,x-k*y]}return(x%p+p)%p}
  const wanted=10054719590565522601n, sample=[];let count=0,nd=0,largest=0,primeCount=0,weightedTrials=0;
  for(let q=A*A+1;q<=M;q++)if(!composite[q]&&(q+1)%5===0){const allowed=new Set();const k=(q+1)/5;
    for(let r=1;r<=A;r++)if(k%r===0){const inverse=inv(r,q);
      for(let s=1;s<=A;s++)if(k%(r*s)===0&&gcd(r,s)===1){
        const t=k/(r*s),a=(q-(s*inverse)%q)%q;
        if(allowed.has(a))throw Error('Non-distinct slope');allowed.add(a);
        for(const mul of [0,1,5,31]){const n=a+q*mul,h=(r*n+s)/q,x=s*t*h;
          if(!Number.isInteger(h)||h<1||x%h||x%s||!(n<5*x&&3*x<=n)||(s+h)%(5*x-n)!==0)throw Error('Weighted target failure');
          weightedTrials++;
        }
        if(wanted%BigInt(q)===BigInt(a)){
          const h=(BigInt(r)*wanted+BigInt(s))/BigInt(q),x=BigInt(s*t)*h;
          if(5n*x<=wanted||3n*x>wanted|| (BigInt(s)+h)%(5n*x-wanted)||x%h||x%BigInt(s))throw Error('BigInt witness failure');
          sample.push({q,r,s,t,k:String(h),x:String(x),firstDivisor:String(s),secondDivisor:String(h),offset:String(5n*x-wanted)});
        }
      }}
    if(allowed.size){count+=allowed.size;primeCount++;largest=Math.max(largest,allowed.size);if(allowed.size>1)nd++;}
  }
  return{maxPrime:M,maxNumeratorAndDenominator:A,primesAboveSlopeSquare:primeCount,multipleSlopePrimes:nd,
    distinctSlopeResidues:count,explicitWeightedTrials:weightedTrials,maximumSlopesAtOnePrime:largest,
    firstMissedByOriginal2677:String(wanted),allVaughanExamplesForThatPrime:sample};
}
console.log(JSON.stringify(vaughanCensus(),null,2));

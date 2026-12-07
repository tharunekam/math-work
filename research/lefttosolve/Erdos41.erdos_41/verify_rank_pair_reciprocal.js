'use strict';

function validate(limit=40) {
  function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
  let scale=1n;
  for(let h=1n;h<=BigInt(limit);h++)scale=scale/gcd(scale,h)*h;
  const per=Array.from({length:limit+1},(_,h)=>h===0?0n:scale/BigInt(h));
  let rows=0,intervals=0,identities=0;
  function check(a){
    rows++;
    const freq=Array(limit+1).fill(0);
    for(let j=1;j<a.length;j++)for(let i=0;i<j;i++)freq[a[j]-a[i]]+=2*(j-i)-1;
    const acc=[0];
    for(let h=1;h<=limit;h++) {
      acc.push(acc[h-1]+freq[h]);
      const sum=a.reduce((u,x,i)=>u+a.slice(i+1).filter(y=>y-x<=h).length**2,0);
      if(sum!==acc[h]||sum>3*h)throw Error('threshold ledger');
      identities++;
    }
    for(let l=1;l<=limit;l++){
      let cost=BigInt(acc[l])*per[l],upper=3n*scale;
      if(cost>upper)throw Error('one height');intervals++;
      for(let h=l+1;h<=limit;h++){
        cost+=BigInt(freq[h])*per[h];upper+=3n*per[h];
        if(cost>upper)throw Error('truncated reciprocal cost');
        intervals++;
      }
    }
  }
  function good(a){
    const seen=new Set();
    for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
      const x=a[i]+a[j]+a[k];if(seen.has(x))return false;seen.add(x);
    }
    return true;
  }
  function next(a,lo){check(a);for(let x=lo;x<=limit;x++){a.push(x);if(good(a))next(a,x+1);a.pop();}}
  next([0],1);
  return {command:'node verify_rank_pair_reciprocal.js',diameter:limit,scaledRationalDenominator:String(scale),
    anchoredRows:rows,thresholdIdentities:identities,exactTruncatedReciprocalTests:intervals};
}
if(require.main===module)process.stdout.write(JSON.stringify(validate(),null,2)+'\n');

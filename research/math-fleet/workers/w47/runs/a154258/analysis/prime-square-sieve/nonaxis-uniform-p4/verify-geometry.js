function verifyNonaxisRectangle(){
  const check=(x,why)=>{if(!x)throw Error(why)};
  const F=[0n,1n];for(let i=2;i<=8200;i++)F.push(F[i-1]+F[i-2]);
  function fd(n){if(n===0)return [0n,1n];let [a,b]=fd(Math.floor(n/2));let c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]}
  let recurrenceChecks=0,gapChecks=0,axisComparisons=0,rectanglePairs=0,residueChecks=0;
  for(let t=5;t<=4096;t++){
    for(const k of [t,t-1,t-2,t-3,2*t-3,2*t-2,2*t-1,2*t,2*t+1]){check(fd(k)[0]===F[k],"independent Fibonacci");recurrenceChecks++}
    const a=F[t]*F[t], b=F[t-3]*F[t-3];
    check(a-F[2*t-2]===F[t-2]*F[t-2],"lower identity");
    check(2n*F[2*t-3]-a===b,"upper identity");
    check(F[2*t-1]>a+b,"large leading index");
    check(F[2*t-1]-F[2*t-4]===2n*F[2*t-3],"ordinary gap");
    check(F[t+1]*F[t+1]-a>a+b,"squared gap");
    gapChecks+=5;
    if(t<=128){
      // Every actual axis below the monotone upper-index bound.
      for(let k=3;k<=2*t;k++)for(let l=2;l<k;l++){
        let d=F[k]-F[l];check(d<=a||d>=a+b,"ordinary positive-c interval");axisComparisons++;
      }
      for(let k=3;k<=t+1;k++)for(let l=2;l<k;l++){
        let d=F[k]*F[k]-F[l]*F[l];check(d<=a||d>=a+b,"squared positive-c interval");axisComparisons++;
      }
    }
  }
  for(let L=8;L<=128;L++){
    let seen=new Set();
    for(let s=2*L;s<=3*L;s++)for(let t=3*L+3;t<=4*L;t++){
      // It suffices to check extreme u=F_L and u=2; all interior u follow.
      check(F[s]-F[L]>0n,"positive correction");
      check(F[s]-2n<F[t-3]*F[t-3],"upper correction");
      let v=F[s]+F[t]*F[t];check(!seen.has(v),"rectangle injectivity");
      seen.add(v);rectanglePairs++;
    }
  }
  for(const L of [31920,63840,100001,127681,255360]){
    const P=31920;
    for(let r=0;r<P;r++){
      const count=(a,b)=>Math.floor((b-r)/P)-Math.floor((a-1-r)/P);
      check(count(2*L,3*L)>=Math.floor((L+1)/P),"ordinary cylinder count");
      check(count(3*L+3,4*L)>=Math.floor((L-2)/P),"squared cylinder count");
      residueChecks+=2;
    }
  }
  return {scope:"Exact arithmetic replay of new separated nonaxis rectangle and the positive-square-gap geometry; not verification of the analytic sieve or a Lean check.",recurrenceChecks,gapChecks,axisComparisons,rectanglePairs,residueChecks,exit:0};
}
if (require.main === module) console.log(JSON.stringify(verifyNonaxisRectangle(),null,2));
module.exports={verifyNonaxisRectangle};

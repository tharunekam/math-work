// Exact finite replay of the reflected-gap profile and the entire triangular margin.
function replay() {
  let profileTests=0, exactProfiles=0, distinctGapSets=0;
  for (let M=2;M<=17;M++) for (let mask=1;mask<(1<<M);mask+=2) {
    const a=[];
    for (let i=0;i<M;i++) if (mask&(1<<i)) a.push(i);
    const k=a.length;
    if(k<2) continue;
    const g=a.map((x,i)=>(a[(i+1)%k]-x+M)%M);
    if (new Set(g).size!==k) continue;
    distinctGapSets++;
    const maxGap=Math.max(...g);
    for (let G=maxGap;G<=maxGap+3;G++) {
      const B=Math.max(0,G+1-k);
      let accumulated=0;
      for(let h=0;h<B;h++) accumulated+=g.filter(x=>x<=h).length;
      const direct=g.reduce((v,x)=>v+Math.max(0,B-x),0);
      const clipped=g.reduce((v,x)=>v+Math.min(k,G+1-x),0);
      if(accumulated!==direct || clipped+direct+M!==k*(G+1) ||
        2*clipped<k*(k+1) || 2*(M+direct)+k*(k-1)>2*k*G) throw Error("gap profile");
      profileTests++;
      if (2*(M+direct)+k*(k-1)===2*k*G) exactProfiles++;
    }
  }
  let t=0n,Q=0n,smallestMargin=null,whereMin=null,largestIntermediate=0n;
  for(let m=1n;m<=5000000n;m++){
    const next=(t+1n)*(t+2n)/2n;
    if(m===next)t++;
    const T=t*(t+1n)/2n,u=m-T,f=u===0n?t:t+1n;
    if(!(u>=0n&&u<=t&&f*(f+1n)>=2n*m&&(f-1n)*f<2n*m))throw Error("profile inverse");
    Q+=f;
    const six=t*(t+1n)*(2n*t+1n)+6n*(t+1n)*u;
    if(6n*Q!==six)throw Error("closed cumulative minimum");
    if(m<2n)continue;
    const z=2n*m,threshold=z*z+5002n*z,margin=10000n*Q-threshold;
    if(margin<=0n)throw Error("finite strict margin");
    for(const q of [z,z+1n]){
      if(q*q+q+1n+5000n>threshold || q*q-1n+5000n*(q-1n)>threshold)throw Error("order transfer");
    }
    if(smallestMargin===null || margin<smallestMargin){smallestMargin=margin;whereMin=m;}
    largestIntermediate=10000n*six;
  }
  return {distinctGapSets,profileTests,exactProfiles,halfOrdersChecked:4999999,
    finalHalfOrder:5000000,finalCompleteBlock:Number(t),finalProfileMass:String(Q),
    minimumStrictMargin:String(smallestMargin),minimumAtHalfOrder:Number(whereMin),
    largestSixfoldScaledQuantity:String(largestIntermediate)};
}

console.log(JSON.stringify(replay(),null,2));

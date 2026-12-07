'use strict';

function root(n) {
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
}

function verify() {
  const M=16384n, S=1000000000n;
  const tests=[
    {t:[1n,2n],c:[1n,20n],bound:[1n,3n],low:0n},
    {t:[3n,4n],c:[1n,100n],bound:[234n,1000n],low:0n},
    {t:[9n,10n],c:[1n,1000n],bound:[155n,1000n],low:0n}];
  let integralLow=0n;
  function at(i){const u=M*M+i*i,v=4n*i*i*M*M;return {u2:u*u,v};}
  for(let i=1n;i<=M;i++) {
    const {u2,v}=at(i),left=at(i-1n);
    const f=root(S*S*16n*M**4n*(u2+v)/(u2*u2+v*u2+v*v));
    integralLow+=f;
    const whole=u2**3n, rem=whole-v**3n;
    for(const test of tests) {
      const [tn,td]=test.t,[cn,cd]=test.c;
      if(td*left.v<tn*left.u2 || cd*rem<=cn*whole)continue;
      const b=root(cd*rem*S*S/(cn*whole))-3n*S/2n+cn*S*whole/(2n*cd*rem);
      if(b>0n)test.low+=f*b;
    }
  }
  if(346411n**2n<=12n*100000n**2n)throw Error('sqrt 12 upper bound');
  for(const test of tests) {
    const [p,q]=test.bound;
    if(q*(346411n*M*S-100000n*integralLow)*S>=p*100000n*test.low)throw Error('interval bound failed');
  }
  const frac=x=>x.map(String).join('/');
  return {command:'node verify_fixed_increment_cost.js',intervals:String(M),valueScale:String(S),D:2,
    integralLower:frac([integralLow,M*S]),thresholds:tests.map(t=>({startingRankRatio:frac(t.t),
      physicalThresholdOverD:frac(t.c),upperFrequency:frac(t.bound),costLower:frac([t.low,M*S*S])}))};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');

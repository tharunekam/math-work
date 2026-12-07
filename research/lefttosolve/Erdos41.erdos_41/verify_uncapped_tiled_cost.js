'use strict';


function root(n) {
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
}


function verify() {
  const M=2048n,S=1000000000n;
  const tests=[
    {t:[1n,2n],k:10n,H:0n}, {t:[3n,4n],k:50n,H:0n},
    {t:[9n,10n],k:500n,H:0n},{t:[19n,20n],k:4000n,H:0n},{t:[99n,100n],k:500000n,H:0n}];
  const at=i=>{const u=M*M+i*i;return [u*u,4n*i*i*M*M];};
  
  for(let i=1n;i<=M;i++){
    const [u,v]=at(i),[u0,v0]=at(i-1n);
    const w=root(S*S*16n*M**4n*(u+v)/(u*u+v*u+v*v));
    for(const d of tests){
      const [tn,td]=d.t,{k}=d;
      if(td*v0<tn*u0)continue;
      // A fractional-power-free lower denominator at arbitrarily long tilings.
      let a=(td*v0)**3n,b=k*(a-(tn*u0)**3n);
      let leftPow=v0,leftDen=u0,topPow=v,topDen=u;
      for(let blocks=1;blocks<=8;blocks++) {
        if(td*leftPow<tn*leftDen)break;
        const whole=topDen**3n, saving=k*(whole-topPow**3n);
        if(saving*a>b*whole){a=whole;b=saving;}
        leftPow*=v0;leftDen*=u0;topPow*=v;topDen*=u;
      }
      d.H+=w*root(S*S*b/a);
    }
  }
  if(244949n**2n<=6n*100000n**2n)throw Error('sqrt6 upper');
  return {command:'node verify_uncapped_tiled_cost.js',binCount:Number(M),radicalScale:String(S),
    tests:tests.map(d=>{const p=244949n*M*S*S*1000n/(100000n*d.H)+1n;
      return {rankRatio:d.t.join('/'),displacementOverRankCube:'1/'+d.k,strictFrequency:p+'/1000',
        costNumerator:String(d.H),strictIntegerMargin:String(100000n*p*d.H-244949n*1000n*M*S*S)};})};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');

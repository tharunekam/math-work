'use strict';


function root(n) {
  if(n<2n)return n;
  let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
}


function verify() {
  const M=2048n,S=1000000000n;
  const tests=[
    {t:[1n,2n],k:20n,p:315n,q:1000n,H:0n},
    {t:[3n,4n],k:100n,p:229n,q:1000n,H:0n},
    {t:[9n,10n],k:1000n,p:154n,q:1000n,H:0n}];
  const at=i=>{const u=M*M+i*i;return [u*u,4n*i*i*M*M];};
  let I=0n;
  for(let i=1n;i<=M;i++){
    const [u,v]=at(i),[u0,v0]=at(i-1n);
    const w=root(S*S*16n*M**4n*(u+v)/(u*u+v*u+v*v));I+=w;
    for(const d of tests){
      const [tn,td]=d.t,{k,p,q}=d, a=u**3n,b=k*(a-v**3n);
      if(td*v0<tn*u0||b<=a)continue;
      const c1=root(S*S*p*p*b/(q*q*a));
      const c2=root(S*S*(q-p)**3n*b/(q*q*(q*b-p*a)));
      if(c1+c2>S)d.H+=w*(c1+c2-S);
    }
  }
  if(346411n**2n<=12n*100000n**2n)throw Error('square root upper');
  for (const d of tests) if(100000n*d.H<=(346411n*M*S-100000n*I)*S)throw Error('two-class lower bound');
  return {command:'node verify_increment_jensen.js',binCount:Number(M),radicalScale:String(S),I:String(I),
    tests:tests.map(d=>({rankRatio:d.t.join('/'),displacementOverD:'1/'+d.k,frequency:d.p+'/'+d.q,
      costNumerator:String(d.H),strictIntegerMargin:String(100000n*d.H-(346411n*M*S-100000n*I)*S)}))};
}
if(typeof module!=='undefined'&&require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');

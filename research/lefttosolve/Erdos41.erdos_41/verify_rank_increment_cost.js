'use strict';

function isqrt(n) {
  if(n<2n)return n;
  let a=1n << BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}
}

function verify(){
  const M=16384n, S=1000000000n, D=M*S;
  function value(i){
    const u=M*M+i*i, v=4n*i*i*M*M, u2=u*u;
    const top=S*S*16n*M**4n*(u2+v), bottom=u2*u2+v*u2+v*v;
    const x=isqrt(top/bottom);
    if(x*x*bottom>top || (x+1n)**2n*bottom<=top)throw Error('incorrect interval');
    return x;
  }
  let lower=0n;
  for(let i=1n;i<=M;++i)lower+=value(i);
  const upper=lower+value(0n)-value(M)+M;
  // The upper test uses sqrt(12)<346411/100000 and sqrt(10)>316227/100000.
  const H1num=1701n, H1den=200n;
  const H10num=316227n-145000n, H10den=100000n;
  function cert(num, den, hn, hd){
    if((346411n*D-100000n*lower)*hd*den>=num*hn*100000n*lower)throw Error('probability bound failed');
  }
  cert(237n,10000n,H1num,H1den);
  cert(118n,1000n,H10num,H10den);
  if(346411n**2n<=12n*100000n**2n || 316227n**2n>=10n*100000n**2n)throw Error('invalid square-root constants');
  return {command:'node verify_rank_increment_cost.js',intervals:String(M),functionValueScale:String(S),
    integral:{low:String(lower),high:String(upper),denominator:String(D)},
    D2Upper:[{fractionOfCubicIncrement:'1/100',frequencyBound:'237/10000'},
      {fractionOfCubicIncrement:'1/10',frequencyBound:'118/1000'}]};
}
if(typeof module!=='undefined' && require.main===module)process.stdout.write(JSON.stringify(verify(),null,2)+'\n');

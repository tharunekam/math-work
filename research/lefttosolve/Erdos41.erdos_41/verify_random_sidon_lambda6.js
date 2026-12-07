'use strict';

function ceilRoot(x, target, upper) {
  let lo=0n,hi=upper;
  while(lo<hi) {
    const m=(lo+hi)/2n;
    if(x(m)>=target)hi=m;else lo=m+1n;
  }
  return lo;
}

// Rigorous upper Riemann bound; every nontrivial root is rounded up.
function upperIntegral(K=48n,Q=1000000n) {
  const cube=x=>x*x*x;
  const pow3=cube(K);
  const b=Array(Number(K+1n));
  for(let i=0n;i<=K;i++)b[Number(i)]=ceilRoot(cube,(cube(Q)*(pow3+cube(i))+2n*pow3-1n)/(2n*pow3),Q);
  let sum=0n;
  for(let i=0n;i<K;i++)for(let j=0n;j<K;j++) {
    const widthNumer=b[Number(i)]*K-i*Q;
    // y_hi=(1-z_hi)t_hi+z_hi b_hi, denominator K^2*Q.
    const yd=K*K*Q, yn=(K-j-1n)*(i+1n)*Q+(j+1n)*b[Number(i+1n)]*K;
    const denCube=cube(yd);
    const Dnum=denCube+cube(i)*(denCube/pow3)-cube(yn);
    if(Dnum<=0n)throw Error('nonpositive interval');
    const inv=ceilRoot(cube,(cube(Q)*denCube**2n+Dnum**2n-1n)/(Dnum**2n),4n*Q);
    sum+=9n*widthNumer*inv;
  }
  return {upper_num:sum,upper_den:K**3n*Q**2n};
}

function run() {
  const K=192n, Q=1000000n;
  const {upper_num:a,upper_den:b}=upperIntegral(K,Q);
  if(30n*a>=109n*b)throw Error('integral upper bound failed');
  // 3c*(1 - (109/30)*c^3) at c=2/5.
  const num=6n*(30n*125n-109n*8n), den=5n*30n*125n;
  if(10n*den**3n>=13n*num**3n)throw Error('13/10 threshold');
  const gcd=(x,y)=>y?gcd(y,x%y):x, g=gcd(num,den);
  return {grid:Number(K),root_precision:Number(Q),integral_upper_fraction:[a.toString(),b.toString()],
    integral_upper_decimal:Number(a)/Number(b),lower_count_fraction:[(num/g).toString(),(den/g).toString()],
    upper_cubic_price_fraction:[((den/g)**3n).toString(),((num/g)**3n).toString()],price:Number(den**3n)/Number(num**3n)};
}
if(typeof module!=='undefined')module.exports={run};
if(typeof require!=='undefined'&&require.main===module)console.log(JSON.stringify(run()));
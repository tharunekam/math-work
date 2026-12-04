function replay(){
  const check=(b,m)=>{if(!b)throw Error(m)};
  const factors=n=>{let out={}; for(let p=2n;p*p<=n;p++){let k=0;while(n%p===0n){n/=p;k++}if(k)out[String(p)]=k;}if(n>1n)out[String(n)]=1;return out};
  const tau=n=>Object.values(factors(n)).reduce((a,e)=>a*(e+1),1);
  const modpow=(b,e,m)=>{let r=1n;for(;e>0n;e>>=1n,b=b*b%m)if(e&1n)r=r*b%m;return r};
  const W=360360n;
  check(modpow(527n,60n,W)===1n&&modpow(19n,60n,W)===1n&&modpow(29n,60n,W)===1n,"period");
  check((512n*modpow(527n,2300n,W)+10n*2301n**2n-2n)%W===0n,"seed");
  check((modpow(2n,65489n,W)+65488n)%W===0n,"arity seed");
  let count=0;
  for(const B of [3n,5n,7n,9n,15n,21n])for(let d=2;d<=8;d++)for(let a=1;a<=5;a++)for(let e=2;e<=d;e+=2){
    const j=d-e;let u=e,v=0;while(u%2===0){u/=2;v++}
    const A=2n**BigInt(a)*B**BigInt(j), r=2n**BigInt(a)*B**BigInt(d);
    const q=tau(B**BigInt(j)), low=(a+v+3)*q*2**(tau(BigInt(e))-2), high=(a+2)*q*2**tau(BigInt(u));
    check(tau(r-A)>=low&&tau(r+A)>=high,"small offsets");count++;
  }
  const D=7230695474300n,U=D/4n,T=10n*(D+1n)**2n;
  const L=14n*2n**BigInt(tau(D)-2),H=11n*2n**BigInt(tau(U));
  check(D%W===2300n&&(512n*modpow(527n,D,W)+T-2n)%W===0n,"large seed");
  check(T>514n&&L>T+512n&&H>T+512n,"large bounds");
  for(let h=1;h<=100;h++){
    check(6*(60*h+1)**2>31+1200*h,"progression growth");
    check(2300n*modpow(19n,BigInt(60*h),W)*modpow(29n,BigInt(60*h),W)%W===2300n,"progression residue");
  }
  for(let s=1;s<=100;s++){let h=10000+100*s;check(48*(h+1)**2>Math.max(65489,16+s*(20+9*h))+1&&8*h>65491,"arity threshold")}
  return {D:String(D),D_factorization:factors(D),T:String(T),T_bit_length:T.toString(2).length,arity_threshold_checks:100,minus_lower_bit_length:L.toString(2).length,plus_lower_bit_length:H.toString(2).length,progression_checks:100,tau_D:tau(D),tau_odd_D:tau(U),v2:2,weighted_bounds_exact_small_cases:count,wheel_seed_2:Number(modpow(2n,65489n,W)),wheel_seed_527:Number(modpow(527n,2300n,W))};
}
console.log(JSON.stringify(replay()));

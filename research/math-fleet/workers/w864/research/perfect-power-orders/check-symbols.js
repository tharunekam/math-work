'use strict';
function pow(a,e,m) {let r=1n;a=(a%m+m)%m;while(e>0n){if(e%2n)r=r*a%m;a=a*a%m;e/=2n;}return r;}
function trial(n) {
  const factors=[];
  for(let p=2n;p*p<=n;p=(p===2n?3n:p+2n))while(n%p===0n){factors.push(p);n/=p;}
  if(n>1n)factors.push(n);return factors;
}
function verify(q,Y) {
  const d=(Y**q+1n)/(Y+1n),fs=trial(d),e=pow(Y+1n,q-2n,q),red=(Y%3n===0n?1n:(q+1n)/2n);
  const fermat=(pow(3n,q-1n,q*q)-1n)/q;
  const expected=((red-e)*fermat%q+q)%q;
  let actual=0n;
  for(const p of fs) {
    if(p%q!==1n)throw Error('exceptional prime');
    const z=(p-Y%p)%p,h=pow(3n,(p-1n)/q,p);let j=0n;
    while(j<q&&pow(z,j,p)!==h)j++;
    if(j===q||pow(z,q,p)!==1n||z===1n)throw Error('orientation');
    actual=(actual+j)%q;
  }
  if(actual!==expected)throw Error('wrong formula at q='+q+', Y='+Y);
  return actual===0n;
}
function run() {
  const totals={},bound=1000000000000n;
  for(const q of [5n,7n,11n,13n,17n,19n,23n,29n,31n]) {
    let zeros=0,nonzeros=0;
    for(let Y=1n;;Y++){
      if((Y**q+1n)/(Y+1n)>bound)break;
      if(Y%3n===2n||(Y+1n)%q===0n)continue;
      if(verify(q,Y))zeros++;else nonzeros++;
    }
    totals[String(q)]={zeros,nonzeros};
  }
  return {bound:String(bound),byPrime:totals};
}
if(require.main===module)console.log(JSON.stringify(run()));

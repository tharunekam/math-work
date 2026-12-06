"use strict";
function check() {
  const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53].map(BigInt);
  const centers=[[1n,3n],[2n,5n],[3n,7n],[5n,11n]];
  function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b];}return a;}
  function phi(value){
    let result=value,rest=value;
    for(const p of primes)if(rest%p===0n){result=result/p*(p-1n);while(rest%p===0n)rest/=p;}
    if(rest!==1n)throw Error("uncovered prime in totient input");
    return result;
  }
  const count={squarefreeLabels:0,centerTests:0,exactLayerTests:0,nontrivialH:0,nontrivialJ:0,nontrivialSecondGcd:0};
  function visit(i,m,tot){
    if(i<primes.length){visit(i+1,m,tot);visit(i+1,m*primes[i],tot*(primes[i]-1n));return;}
    if(m===1n)return;
    const common=gcd(m,tot),c=tot/common,d=m/common;
    const q=primes.filter(p=>d%p===0n).at(-1),t=d/q,n=q-1n,T=phi(t),h=gcd(c,n),j=gcd(c/h,T),v=n/h,D=T/j;
    const J0=gcd(c,phi(d)),d1=phi(d)/J0,c1=c/J0,J1=gcd(c1,phi(d1));
    if(J0!==h*j||d1!==D*v||phi(d1)%phi(v)!==0n||phi(d1)/phi(v)>D)throw Error("layer identities");
    count.squarefreeLabels++;count.exactLayerTests++;
    if(h>1n)count.nontrivialH++;if(j>1n)count.nontrivialJ++;if(J1>1n)count.nontrivialSecondGcd++;
    for(const [a,b] of centers){
      const A=a*t,k=b*c-a*d,y=A+k;
      if(k===0n||y===0n)continue;
      if(y%h!==0n||gcd(A,y/h)>a*b)throw Error("reduced shift");
      const L=A*v+y/h,G=gcd(L,phi(v));
      if(L!==b*j*c1||J1>D*G||J0*J0*J1>t*t*h*h*G)throw Error("weight bound");
      count.centerTests++;
    }
  }
  visit(0,1n,1n);
  return count;
}
module.exports={check};
if(require.main===module)console.log(JSON.stringify(check(),null,2));

"use strict";

function wilsonExample(n) {
  const primes=[];for(let i=2;primes.length<n-1;i++)if(primes.every(p=>i%p!==0))primes.push(i);
  const C=primes.reduce((h,p)=>h*BigInt(p),1n);
  function pow(a,x,n){let t=1n;while(x){if(x%2n)t=t*a%n;a=a*a%n;x>>=1n;}return t}
  function prime64(n){const max=1n<<64n;if(n<2n||n>=max)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false;}let d=n-1n,s=0;while(!(d%2n)){d/=2n;s++;}return [2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(a=>{if(a%n===0n)return true;let h=pow(a%n,d,n);if(h===1n||h===n-1n)return true;for(let j=1;j<s;j++){h=h*h%n;if(h===n-1n)return true;}return false})}
  function inverse(a,b){let t=0n,v=1n,r=b,q=a%b;while(q){const d=r/q;[t,v]=[v,t-d*v];[r,q]=[q,r-d*q]}return (t%b+b)%b;}
  let seed=41757301;let tested=0,lim=1n<<64n;
  for(let j=0;j<200000;j++){let a=1n,b=1n,L=[],R=[];for(const p of primes){seed=(Math.imul(seed,1664525)+1013904223)>>>0;if(seed>>>31){a*=BigInt(p);L.push(p)}else{b*=BigInt(p);R.push(p)}}if(a<=2n||b<=2n||a>2n*lim||b>2n*lim)continue;const P=b-inverse(a,b),m=P*a,Q=(m+1n)/b;if(m*2n<=C||P<=BigInt(primes.at(-1))||Q<=BigInt(primes.at(-1))||P===Q||P>=lim||Q>=lim)continue;tested++;if(!prime64(P)||!prime64(Q))continue;const D=C/2n,r=D%4n===1n?D:D-1n;return {n,m:String(m),first_n_minus_one_primorial:String(C),spare_odd_product:String(D),earlier_r:String(r),left_fixed:L,right_fixed:R,large_left_prime:String(P),large_right_prime:String(Q),min_n_modulus:String(C*(P<Q?P:Q)),excess:"1",twice_two_largest:String(2n*P*Q),tested};}return null;}

function primeCertificates(sample){
 const witnesses={};
 function pow(a,x,n){let b=1n;while(x){if(x&1n)b=b*a%n;a=a*a%n;x>>=1n}return b}
 function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
 function quick(n){if(n<2n)return false;for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]){if(n===p)return true;if(n%p===0n)return false;}let d=n-1n,s=0;while(!(d&1n)){d/=2n;s++}return [2n,325n,9375n,28178n,450775n,9780504n,1795265022n].every(a=>{if(a%n===0n)return true;let t=pow(a%n,d,n);if(t===1n||t===n-1n)return true;for(let i=1;i<s;i++){t=t*t%n;if(t===n-1n)return true}return false})}
 function rho(n){if(!(n&1n))return 2n;for(let c=1n;;c++){let a=2n,b=2n,d=1n;const step=v=>(v*v+c)%n;for(let k=0;k<500000&&d===1n;k++){a=step(a);b=step(step(b));d=gcd(a-b,n)}if(d>1n&&d<n)return d}}
 function factor(n,out){if(n===1n)return;if(quick(n)){out.push(n);return}const d=rho(n);factor(d,out);factor(n/d,out)}
 function certify(p){if(witnesses[p.toString()])return;if(p===2n){witnesses["2"]={p:"2"};return}const factors=[];factor(p-1n,factors);const counts=new Map();for(const q of factors)counts.set(q,(counts.get(q)||0)+1);const children=[...counts].sort((a,b)=>a[0]<b[0]?-1:1);for(const [q] of children)certify(q);if(children.reduce((a,[q,e])=>a*q**BigInt(e),1n)!==p-1n)throw Error("incomplete factorization");let a=2n;while(a<p&&!(pow(a,p-1n,p)===1n&&children.every(([q])=>gcd(pow(a,(p-1n)/q,p)-1n,p)===1n)))a++;if(a===p)throw Error("no certificate");witnesses[String(p)]={p:String(p),a:String(a),factors:children.map(([q,e])=>[String(q),e])}}
 for(const s of sample){for(const p of [s.large_left_prime,s.large_right_prime,...s.left_fixed,...s.right_fixed])certify(BigInt(p))}
 return witnesses
}

const samples=[24,25,26,27].map(wilsonExample);
console.log(JSON.stringify({samples,primality_certificates:primeCertificates(samples)},null,2));

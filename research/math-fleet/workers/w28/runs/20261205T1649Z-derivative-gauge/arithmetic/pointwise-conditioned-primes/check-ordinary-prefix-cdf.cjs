"use strict";

function verifyPrefixCdf(){
  function gcd(a,b){while(b){const t=a%b;a=b;b=t}return a}
  function plus(a,b){const q=gcd(a[1],b[1]),n=a[0]*(b[1]/q)+b[0]*(a[1]/q),d=(a[1]/q)*b[1],g=gcd(n<0n?-n:n,d);return[n/g,d/g]}
  function equal(a,b){return a[0]*b[1]===b[0]*a[1]}
  const primes=[];
  for(let p=2;p<600;p++)if(!primes.some(q=>q*q<=p&&p%q===0))primes.push(p);
  const A=[[0n,1n]];
  for(let m=1;m<600;m++){
    let tot=1n,sf=true;
    for(const p of primes){if(p>m)break;if(m%(p*p)===0){sf=false;break}if(m%p===0)tot*=BigInt(p-1)}
    A.push(plus(A[m-1],sf?[1n,tot]:[0n,1n]));
  }
  let cases=0,words=0;
  for(const y of [3,5,7,11,13,17,19,23]){
    const ps=primes.filter(p=>p<=y),den=ps.reduce((v,p)=>v*BigInt(p),1n),none=ps.reduce((v,p)=>v*BigInt(p-1),1n),mass=[];
    for(let k=0;k<2**ps.length;k++){
      let product=1n,weight=1n;
      ps.forEach((p,i)=>{if(k&(1<<i))product*=BigInt(p);else weight*=BigInt(p-1)});
      mass.push([product,weight]);words++;
    }
    for(let x=y+1;x<y*y;x++){
      const direct=mass.reduce((v,w)=>w[0]<=BigInt(x)?v+w[1]:v,0n);
      let a=A[x];
      for(const q of primes){if(q<=y||q>x)continue;const b=A[Math.floor(x/q)];a=plus(a,[-b[0],b[1]*BigInt(q-1)])}
      if(!equal([direct,den],[a[0]*none,a[1]*den]))throw Error('prefix CDF mismatch');cases++;
    }
  }
  return {prefixCutoffs:8,ordinaryMaskWords:words,exactCdfComparisons:cases,scope:'Exact comparison of the ordinary prefix law with the one-large-prime divisor sum. The limiting Poisson input and PNT are proved separately.'};
}

console.log(JSON.stringify(verifyPrefixCdf(), null, 2));

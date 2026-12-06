'use strict';
function trial(n){const a=[];for(let p=2n;p*p<=n;p=(p===2n?3n:p+2n))while(n%p===0n){a.push(p);n/=p;}if(n>1n)a.push(n);return a;}
function pow(a,e,n){let r=1n;while(e){if(e%2n)r=r*a%n;a=a*a%n;e/=2n;}return r;}
function run() {
 const equality=[],tests=[];
 for(let M=2;M<=50;M++){
  const N=2n**BigInt(M)+1n,ps=trial(N),composite=ps.length>1,tiny=2n**BigInt(Math.floor(M/3));
  if(composite) for(const p of new Set(ps)){
    let d=p-1n,w=0;while(d%2n===0n){d/=2n;w++;}
    if(3*w>M)throw Error('size');
    if(3*w===M)equality.push([M,String(p)]);
  }
  let allBase=0;
  if(composite)for(let a=1n;a<=100n;a++){
    if((pow(a,N-1n,N)===1n)!==(pow(a,tiny,N)===1n))throw Error('reduced exponent');
    allBase++;
  }
  if(M%2===0 && (composite&&pow(3n,N-1n,N)===1n)!==(pow(3n,tiny,N)===1n))throw Error('base three');
  tests.push(allBase);
 }
 return {allExponents:49,compositeBaseComparisons:tests.reduce((a,b)=>a+b),equality};
}
if(require.main===module)console.log(JSON.stringify(run()));

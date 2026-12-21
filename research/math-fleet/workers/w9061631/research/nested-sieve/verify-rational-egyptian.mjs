function exactEgyptianAudit() {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a;}
  function reduced(a,b){if(!b)throw Error("undefined rational");const g=gcd(a,b);return b<0n?[-a/g,-b/g]:[a/g,b/g];}
  function add(u,v){return reduced(u[0]*v[1]+v[0]*u[1],u[1]*v[1]);}
  const same=(a,b)=>a[0]*b[1]===b[0]*a[1];
  function coefficients(m,h){let cs=[1n];for(let i=m;i<h;i++)cs=[2n,...cs.map(z=>2n*z)];return [...Array(m-1).fill(1n),...cs];}
  let sharpTests=0,termChecks=0,curveChecks=0,positiveIntegerDenominatorHits=0,properRemainderIntegerValues=0;
  for(let h=1;h<=18;h++)for(let m=1;m<=h;m++)for(const P of [1n,20n,1260n])for(let k=0n;k<=25n;k++){
    const p=1n+P*k,cs=coefficients(m,h);if(cs.length!==h)throw Error("length");
    let total=[0n,1n];
    for(const c of cs){if(c<=0n)throw Error("nonpositive");total=add(total,[1n,c*p]);termChecks++;}
    if(!same(total,[BigInt(m),p]))throw Error("sharpness mismatch");
    sharpTests++;
  }
  for(let k=0n;k<=10000n;k++){
    const n=1n+20n*k,x=1n+4n*k,y=n*x,z=reduced(y,3n);
    if(!same(add(add([1n,x],[1n,y]),[z[1],z[0]]),[5n,n]))throw Error("curve identity");
    if(z[1]===1n)positiveIntegerDenominatorHits++;
    const pert=add(z,[1n,k+1n]);
    if(pert[1]===1n)properRemainderIntegerValues++;
    if(k>2n&&pert[1]===1n)throw Error("unbounded nonzero remainder");
    curveChecks++;
  }
  return {hMax:18,sharpTests,termChecks,curveChecks,positiveIntegerDenominatorHits,properRemainderIntegerValues,
    sharpness:"every exact length h>=m via dyadic coefficients",example:{P:20,m:5,h:3,
    denominators:["4k+1","(1+20k)(4k+1)","(1+20k)(4k+1)/3"],firstCommonMissingClass:"k=0 modulo 3"}};
}
console.log(JSON.stringify(exactEgyptianAudit(),null,2));

'use strict';
function certifyChernickPrimeFamily() {
  const gcd=(u,v)=>{while(v)[u,v]=[v,u%v];return u;};
  const fourth=(x,p)=>((x*x%p)**2)%p;
  const records=[];
  for(let r=3;r<=13;r++){
    const scale=1n<<BigInt(Math.max(0,r-4));
    const slopes=[6n,12n,...Array.from({length:r-2},(_,j)=>18n<<BigInt(j))].map(v=>v*scale);
    let F=[1n];
    for(const a of slopes){
      const G=Array(F.length+1).fill(0n);
      F.forEach((v,j)=>{G[j]+=v;G[j+1]+=a*v;});
      F=G;
    }
    const cases=[];
    for(let a=0;a<=3;a++)for(let b=0;b<=3;b++){
      const s=2n**BigInt(a)*3n**BigInt(b),K=F.slice(1).map((v,j)=>v*s**BigInt(j+1));
      let c=1n;const g=K.reduce(gcd,0n);
      for(const prime of [2n,3n])while(g%(prime*c)**4n===0n)c*=prime;
      const A=K.map(v=>v/c**4n);
      let obstruction=null;
      for(const p of [256,5,13,17]){
        const mod=BigInt(p), powers=new Set(Array.from({length:p},(_,n)=>fourth(n,p)));
        let admitted=0;
        for(let x=0;x<p;x++){
          const u=BigInt(fourth(x,p)),t=s*u;
          // A prime 5 or 13 cannot divide k^4+1. A designated prime
          // factor cannot equal 17, since every linear factor is 1 modulo 3.
          if(p!==256&&slopes.some(v=>(v*t+1n)%mod===0n))continue;
          const value=A.reduceRight((acc,k)=>(acc*u+k)%mod,0n);
          if(powers.has(Number(value)))admitted++;
        }
        if(!admitted){obstruction=p;break;}
      }
      const row={a,b,s:String(s),contentFourthRoot:String(c),obstruction};
      if(!obstruction)row.normalizedPolynomial=A.map(String);
      cases.push(row);
    }
    const remaining=cases.filter(row=>!row.obstruction).map(row=>row.s).join(',');
    const expected=r===3?'1,36':r%2===0?'18':'72';
    if(remaining!==expected)throw Error('Unexpected surviving classes at rank '+r+': '+remaining);
    records.push({rank:r,cases});
  }
  const cycles=[5,13].map(p=>{
    const powers=[];let v=1;
    do{powers.push(v);v=2*v%p;}while(v!==1);
    if(powers.length!==p-1)throw Error('2 must be primitive');
    return {prime:p,powers,logOfThree:powers.indexOf(3)};
  });
  const residueClasses=[];
  for(let rankMod=0;rankMod<4;rankMod++){
    const survivors=[];
    for(let a=0;a<4;a++)for(let b=0;b<4;b++){
      if(cycles.every(c=>(2*rankMod-5+a+c.logOfThree*(2+b))%4===0))survivors.push([a,b]);
    }
    if(survivors.length!==1||survivors[0][1]!==2)throw Error('Unexpected exponent classes');
    const a=survivors[0][0],j=((5-rankMod-a)%4+4)%4;
    // v_2 of 18*2^j*2^(r−4)*s is r−3+j+a.
    if((rankMod-3+j+a-2)%4!==0)throw Error('Incorrect Sophie Germain index');
    residueClasses.push({rankMod,a,b:2,j});
  }
  return {records,cycles,residueClasses};
}
if(require.main===module){
  const actual=certifyChernickPrimeFamily();
  require('node:assert/strict').deepEqual(actual,require('./verified.json'));
  console.log(JSON.stringify(actual));
}

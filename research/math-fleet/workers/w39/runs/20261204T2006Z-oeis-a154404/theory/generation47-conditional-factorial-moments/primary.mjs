const data={"soft":[[5,20],[11,10],[31,30],[61,60]],"leaf":{"7":[[13,28],[29,14],[211,42],[421,84]],"11":[[89,44],[199,22],[19801,132],[9901,66]],"13":[[79,78],[233,52],[521,26],[859,78],[135721,156]],"17":[[919,102],[1597,68],[3469,102],[3571,34],[6376021,204]],"19":[[37,76],[113,76],[229,114],[797,228],[9349,38],[54833,228],[95419,114]]},"pairs":{"7":[71,70],"11":[331,110],"13":[131,130],"17":[1021,510],"19":[191,190]}};
function primary(data) {
 const check=(x,m)=>{if(!x)throw Error(m)};
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const lcm=(a,b)=>a/gcd(a,b)*b;
 const f=(n,p)=>{let a=0,b=1;for(let i=0;i<n;i++)[a,b]=[b,(a+b)%p];return a};
 const prime=p=>{if(p<2)return false;for(let k=2;k*k<=p;k++)if(p%k===0)return false;return true};
 const order=(P,p)=>{let a=0,b=1;for(let k=1;k<=P;k++){[a,b]=[b,(a+b)%p];if(a===0&&b===1)return k}return 0};
 const rows=[];let cells=0;
 function row(p,P,group,support,chosen){
  check(prime(p)&&order(P,p)===P,"prime/order "+p);
  const Q=P/gcd(P,6);const L=support.reduce((x,y)=>x*y,12);
  check(L%Q===0,"effective period "+p);
  const projections=new Map();
  for(let u=1;u<L;u+=12){if(support.some(e=>u%e===0))continue;let key=support.map(e=>u%e).join(",");projections.set(key,f((6*u)%P,p))}
  check(projections.size===support.reduce((x,e)=>x*(e-1),1),"fiber size");
  check(new Set(projections.values()).size===projections.size&&[...projections.values()].every(v=>v!==0),"one-hit nonzero "+p);
  const R=projections.get(chosen.join(","));check(R!==undefined,"chosen");
  cells+=projections.size;rows.push({p,P,group,support,chosen,R});
 }
 data.soft.forEach(([p,P],i)=>row(p,P,"soft",[5],[i+1]));
 for(const [e,items] of Object.entries(data.leaf)){const ell=+e;items.forEach(([p,P],i)=>row(p,P,"hard",[ell],[i+1]));let [p,P]=data.pairs[e];row(p,P,"hard",[5,ell],[1,ell-1]);}
 check(new Set(rows.map(x=>x.p)).size===rows.length,"distinct primes");
 let R=1n,M=2n;for(const x of rows){let p=BigInt(x.p),v=BigInt(x.R);let k=0n;while((R+M*k)%p!==v)k++;R+=M*k;M*=p;} // at most 6.4m iterations; exact
 check(R%2n===1n&&rows.every(x=>R%BigInt(x.p)===BigInt(x.R)),"CRT");
 const rat=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a<0n?-a:a,b);return [a/g,b/g]};
 const add=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
 const mul=(x,y)=>rat(x[0]*y[0],x[1]*y[1]); const str=x=>x.join("/");
 let marginal=rat(1),hub=rat(0),lambda=rat(1,2),total=4,yes1=1,yesOther=1;
 for(const [e,items] of Object.entries(data.leaf)){let N=+e-1,h=items.length; marginal=add(marginal,add(rat(h,N),rat(1,4*N))); hub=add(hub,rat(1,4*(N-h-1)));lambda=mul(lambda,rat(N-h-1,N));total*=N;yes1*=N-h-1;yesOther*=N-h;}
 let avoiding=yes1+3*yesOther;check(hub[0]*2n<hub[1],"hub budget");check(marginal[0]>3n*marginal[1],"old expectation");check(BigInt(avoiding)*lambda[1]>=BigInt(total)*lambda[0],"lower bound");
 check(rows.filter(x=>x.group==="soft").map(x=>x.chosen[0]).join(",")==="1,2,3,4","soft partition");
 return {status:"PASS",rows,cells,M:M.toString(),R:R.toString(),period:Object.keys(data.leaf).reduce((x,e)=>lcm(x,12*5*(+e)),12),total,avoiding,avoidance:str(rat(avoiding,total)),lambdaProduct:str(lambda),marginal:str(marginal),hub:str(hub),softPairIntersections:0,softHitsOnAvoiding:1};
}
console.log(JSON.stringify(primary(data),null,2));

"use strict";
const {field}=require("./frobenius-gap-chain-replay.js");
function audit(p,m){
  const Q=p**m,F=field(p,4*m),v=F.M/(Q-1),code=new Int32Array(v).fill(-1);
  const minus=(x,y)=>F.add(x,F.mul(p-1,y));
  const divide=(x,y)=>F.exp[(F.log[x]-F.log[y]+F.M)%F.M];
  const buckets=new Map(),sample=[];
  const check=(a,t)=>{if(!a)throw Error(t);};
  for(let e=0;e<v;e++){
    const x=F.exp[e],xx=F.fp(x,Q),xxx=F.fp(xx,Q),xxxx=F.fp(xxx,Q);
    if(x===xxx)continue;
    const t=divide(F.mul(minus(x,xxx),minus(xx,xxxx)),F.mul(minus(x,xxxx),minus(xx,xxx)));
    const lam=minus(t,1);check(F.fp(lam,Q+1)===1&&lam!==p-1,"norm-one");
    if(!buckets.has(lam)){buckets.set(lam,buckets.size);sample.push(e);}
    code[e]=buckets.get(lam);
  }
  check(buckets.size===Q&&[...code].filter(x=>x<0).length===Q+1,"partition totals");
  const base=[0];for(let i=0;i<Q-1;i++)base.push(F.exp[i*F.M/(Q-1)]);
  for(let j=0;j<Q;j++){
    const th=F.exp[sample[j]],line=[0,...base.map(x=>F.log[F.add(th,x)]%v)],all=new Set();
    for(const a of line)for(const b of line)if(a!==b){
      const diff=(a-b+v)%v;check(code[diff]===j,"quotient fibre");all.add(diff);
    }
    check(all.size===Q*(Q+1),"B2 and exact cardinality");
  }
  function cp(a,b){while(b){const t=a%b;a=b;b=t;}return a===1;}
  function red(a){while(a%p===0)a/=p;return a;}
  let tests=0,ordinary=0,special=0,maxOrdinary=0;
  for(let r=1;r<=11;r++)for(let s=1;s<=11;s++)if(cp(r,s)){
    const f=new Int32Array(Q*Q);
    for(let t=0;t<v;t++){
      const i=code[(r*t)%v],j=code[(s*t)%v];
      if(i>=0&&j>=0)f[i*Q+j]++;
    }
    if(red(r)===red(s)){
      for(const [li,i] of buckets) for(const [lj,j] of buckets){
        const same=F.fp(li,s)===F.fp(lj,r);
        check(f[i*Q+j]===(same?Q*(Q+1):0),"Frobenius dichotomy");
      }
      special++;
    }else{
      const x=Math.max(...f);check(x<=8*red(r)*red(s)*(Q+1),"Bezout bound");
      maxOrdinary=Math.max(maxOrdinary,x);ordinary++;
    }
    tests++;
  }
  return {p,Q,v,normClasses:buckets.size,ratioTests:tests,ordinary,special,maxOrdinary};
}
for(const data of [[2,2],[2,3],[3,1],[5,1],[7,1],[3,2],[11,1],[17,1],[3,3]])
 console.log(JSON.stringify(audit(...data)));

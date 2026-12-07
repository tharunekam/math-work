"use strict";
const {field}=require("./frobenius-gap-chain-replay.js");
function check(t,m){if(!t)throw Error(m);}
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function audit(p,m){
  const Q=p**m,F=field(p,3*m),v=F.M,code=new Int32Array(v).fill(-1),id=new Map(),sample=[];
  const minus=(x,y)=>F.add(x,F.mul(p-1,y));
  const divide=(x,y)=>F.exp[(F.log[x]-F.log[y]+v)%v];
  for(let e=0;e<v;e++){
    const x=F.exp[e],y=F.fp(x,Q),z=F.fp(y,Q);if(x===y)continue;
    const tau=divide(minus(x,z),minus(y,z));check(F.fp(tau,Q+1)===minus(tau,1),"cubic index");
    if(!id.has(tau)){id.set(tau,id.size);sample.push(e);}
  }
  for(let e=0;e<v;e++){
    const x=F.exp[e],y=F.fp(x,Q),z=F.fp(y,Q);if(x===y)continue;
    const tau=divide(F.mul(minus(x,z),minus(y,1)),F.mul(minus(x,1),minus(y,z)));
    check(id.has(tau),"gap index");code[e]=id.get(tau);
  }
  check(id.size===Q+1&&[...code].filter(i=>i<0).length===Q-1,"partition");
  const K=[0];for(let i=0;i<Q-1;i++)K.push(F.exp[i*v/(Q-1)]);
  for(let i=0;i<=Q;i++){
    const line=K.map(z=>F.log[F.add(F.exp[sample[i]],z)]),D=new Set();
    for(const x of line)for(const y of line)if(x!==y){
      const d=(x-y+v)%v;check(code[d]===i,"Bose line");D.add(d);
    }
    check(D.size===Q*(Q-1),"fibre size");
  }
  let normal=0,special=0,maxOrdinary=0;
  const red=k=>{while(k%p===0)k/=p;return k;};
  for(let r=1;r<=11;r++)for(let s=1;s<=11;s++)if(gcd(r,s)===1){
    const cnt=new Int32Array((Q+1)**2);
    for(let t=0;t<v;t++){const i=code[r*t%v],j=code[s*t%v];if(i>=0&&j>=0)cnt[i*(Q+1)+j]++;}
    if(red(r)===red(s)){
      for(const [ti,i] of id)for(const [tj,j] of id)
        check(cnt[i*(Q+1)+j]===(F.fp(ti,s)===F.fp(tj,r)?Q*(Q-1):0),"Frobenius match");
      special++;
    }else{const z=Math.max(...cnt);check(z<=8*red(r)*red(s)*(Q+1),"rational upper");maxOrdinary=Math.max(maxOrdinary,z);normal++;}
  }
  const fixed=[];
  for(let e=1;e<=6;e++){
    const g=gcd(m,e),k=e/g;let observed=0,expected=0;
    for(const tau of id.keys())if(F.fp(tau,p**e)===tau)observed++;
    if(k%3===0)expected=p**g+1;
    else for(const x of K)if(F.fp(x,p**g)===x&&F.add(minus(F.mul(x,x),x),1)===0)expected++;
    check(expected===observed,"fixed-fibre formula");fixed.push(observed);
  }
  return {p,Q,v,fibres:id.size,normal,special,maxOrdinary,fixed};
}
for(const data of [[2,1],[2,2],[2,3],[2,4],[3,1],[3,2],[3,3],[5,1],[7,1],[11,1],[17,1]])
 console.log(JSON.stringify(audit(...data)));

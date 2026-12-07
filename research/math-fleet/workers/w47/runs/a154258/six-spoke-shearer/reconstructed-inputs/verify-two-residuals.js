"use strict";
function quotientForPair(q0,q1,m){
  function fib(n){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2)),c=a*(2n*b-a),d=a*a+b*b;return n%2?[d,c+d]:[c,d]}
  const luc=n=>{const [a,b]=fib(n);return 2n*b-a};
  const exact=(a,b)=>{if(a%b)throw Error("Lucas division failed");return a/b};
  const primitive=m=>exact(luc(m*q0*q1)*luc(m),luc(m*q0)*luc(m*q1));
  const root=primitive(1);return m===1?root:exact(primitive(3),root);
}

function pairProjection(S,m,ptext,direct) {
  const P=BigInt(ptext),D=S[0]*S[1],period=2*m*D;
  function fib(n) {
    if(!n)return [0n,1n];
    const [a,b]=fib(Math.floor(n/2)),c=a*((2n*b+P-a)%P)%P,d=(a*a+b*b)%P;
    return n%2?[d,(c+d)%P]:[c,d];
  }
  const f=[0n,1n];for(let i=2;i<6*D+2;i++)f.push((f[i-1]+f[i-2])%P);
  const actual=n=>direct?f[n]:fib(n)[0];
  const isPeriod=n=>f[n]===0n&&f[n+1]===1n;
  if(!isPeriod(period)||[...S,2,...m===3?[3]:[]].some(q=>isPeriod(period/q)))throw Error("period mismatch");
  const sides=[2,4].map(h=>Array.from({length:D},(_,s)=>actual(6*s+h)));
  function maxima(j,comp) {
    const sq=Array.from({length:D},(_,t)=>actual(6*t+j)**2n%P);
    const best=[0,0,0];
    for(let g=0;g<comp;g++){
      const target=new Map();
      for(let t=g;t<D;t+=comp)for(let h=0;h<2;h++)for(const x of sides[h]){
        let r=x+sq[t];if(r>=P)r-=P;
        if(direct){
          const prior=target.get(r)??0;
          const lhs=prior%65536,rhs=prior>>>16;
          if((h?rhs:lhs)===65535)throw Error("count overflow");
          target.set(r,prior+(h?65536:1));
        }else{
          const key=r*2n+BigInt(h);
          target.set(key,(target.get(key)??0)+1);
        }
      }
      for(const [k,w] of target){
        let a,b;if(direct){a=w%65536;b=w>>>16}else{a=target.get(k&~1n)??0;b=target.get(k|1n)??0}
        best[0]=Math.max(best[0],a);best[1]=Math.max(best[1],b);best[2]=Math.max(best[2],a+b);
      }
    }
    return best;
  }
  const phases=direct?[0,1,2,3,4,5]:m===1?[0]:[0,1];
  function projected(comp){
    const a=phases.map(j=>maxima(j,comp));
    return direct?a:Array.from({length:6},(_,j)=>a[m===1||j%3===0?0:1]);
  }
  return [String(ptext),m,projected(1),Object.fromEntries(S.map(q=>[String(q),projected(D/q)]))];
}

module.exports={pairProjection};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
  const known=read("pair-incidences.json");
  for(const row of read("two-residual-pair-incidences.json")){
    const P=BigInt(row.prime);
    let rem=quotientForPair(...row.support,row.mode);
    for(const old of known.filter(o=>String(o.support)===String(row.support)&&o.mode===row.mode)){
      const p=BigInt(old.prime);
      if(rem%p!==0n)throw Error("Expected divisor absent");
      while(rem%p===0n)rem/=p;
    }
    if(rem!==P||P<3n||P%2n===0n||P>=2n**51n)throw Error("Unexpected prime candidate");
    const n=Number(P);
    for(let f=3;f*f<=n;f+=2)if(n%f===0)throw Error("Composite residual "+n);
    const expected=[row.prime,row.mode,row.full,row.partial];
    for(const direct of [true,false])if(JSON.stringify(pairProjection(row.support,row.mode,row.prime,direct))!==JSON.stringify(expected))throw Error("Exact-phase disagreement");
    console.log(row.prime+" prime, exact period and six full/partial phase tables agree");
  }
  
}

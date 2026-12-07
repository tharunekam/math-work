"use strict";
const fs=require("node:fs"),path=require("node:path");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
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
const all=read("pair-incidences.json");
for(const t of read("additional-pair-targets.json")){
 const z=all.find(r=>r.prime===t.p&&r.mode===t.m&&r.support.join()===t.S.join());
 if(!z)throw Error("Missing target");
 const expected=[z.prime,z.mode,z.full,z.partial];
 for(const mode of [false,true])if(JSON.stringify(pairProjection(t.S,t.m,t.p,mode))!==JSON.stringify(expected))throw Error("Mismatch "+t.p);
 process.stdout.write("Verified "+t.p+"\n");
}

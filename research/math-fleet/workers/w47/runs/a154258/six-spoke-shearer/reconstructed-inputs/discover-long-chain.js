"use strict";
const fs=require("node:fs");
const {modpow2,probable,rootFloor,rootMod,cmRepresent,primeList,discriminants,hilbertPoly,ellipticLink}=require("./generate-226-elliptic-chain.js");
function gcdInt(a,b){while(b){const r=a%b;a=b;b=r}return a<0n?-a:a}
function jacobiInt(a,n){
 a=(a%n+n)%n;let s=1;
 while(a!==0n){while((a&1n)===0n){a>>=1n;const r=n%8n;if(r===3n||r===5n)s=-s}
 [a,n]=[n,a];if(a%4n===3n&&n%4n===3n)s=-s;a%=n}return n===1n?s:0;
}
function smallRadicalRoot(n){
 const roots=new Map(),signs=new Map();let z=2n;while(jacobiInt(z,n)!==-1)z++;
 const inv=modpow2(z,n-2n,n);
 return function sqrt(t){
  const sign=t<0n?-1n:1n;let k=Number(t*sign);if(!Number.isSafeInteger(k)||k===0)throw Error("unexpected discriminant");
  if(jacobiInt(t,n)!==1)return null;
  let a=1n,neg=0;const terms=sign<0n?[-1n]:[];
  for(let p=2;p*p<=k;p++){let e=0;while(k%p===0){k/=p;e++}if(e>1)a=a*BigInt(p)**BigInt(e>>1)%n;if(e&1)terms.push(BigInt(p))}
  if(k>1)terms.push(BigInt(k));
  for(const p of terms){if(!roots.has(p)){const s=jacobiInt(p,n);signs.set(p,s);const u=rootMod(s===-1?p*z:p,n);if(u===null)throw Error("square root");roots.set(p,u)}
    a=a*roots.get(p)%n;if(signs.get(p)===-1)neg++}
  if(neg%2)throw Error("wrong quadratic character");
  while(neg>0){a=a*inv%n;neg-=2}
  if((a*a-t)%n)throw Error("radical square mismatch");return a;
 };
}
function makeSearch(){
 const ps=primeList(300000).map(BigInt),clumps=[];
 for(let i=0;i<ps.length;i+=160){const group=ps.slice(i,i+160);clumps.push([group,group.reduce((a,b)=>a*b,1n)])}
 const sets=[[90,10],[390,14],[1266,20],[5000,28],[13000,36]].map(([b,k])=>discriminants(b,k));
 const polys=new Map();
 return function next(n,banned){
  const root=smallRadicalRoot(n),usedD=new Set(),orders=new Set();
  for(const ds of sets)for(const d of ds){if(usedD.has(d))continue;usedD.add(d);
    for(const [t,v] of cmRepresent(n,BigInt(d),root)){
      const traces=[t];if(d===3)traces.push((t+3n*v)/2n,(t-3n*v)/2n);if(d===4)traces.push(2n*v);
      for(const tr of traces)for(const s of [1n,-1n]){
        const m=n+1n+s*tr,mkey=String(m);if(orders.has(mkey))continue;orders.add(mkey);
        let q=m;
        for(const [group,prod] of clumps){if(gcdInt(q,prod)===1n)continue;for(const p of group)while(q%p===0n)q/=p}
        if(q>=n||q<=(rootFloor(rootFloor(n))+2n)**2n||banned.has(String(q))||!probable(q))continue;
        if(!polys.has(d))polys.set(d,hilbertPoly(d));
        const o={N:String(n),D:d,t:String(t),v:String(v),m:mkey,q:String(q)};
        const link=ellipticLink(o,polys.get(d));if(link)return {order:o,link};
      }
    }
  }
  return null;
 };
}
async function resumeChain(subject,path,bans,save){
 const next=makeSearch();
 let current=path.length?BigInt(path.at(-1).link.q):BigInt(subject),since=0;
 for(;;){
  if(current<25000000n){
    for(let p=2n;p*p<=current;p++)if(current%p===0n)throw Error("composite leaf");
    await save(path,bans,true);return;
  }
  const id=String(current),step=next(current,new Set(bans[id]||[]));
  if(step){path.push(step);current=BigInt(step.link.q);since++;
    if(since>=4){await save(path,bans,false);since=0}
  }else{if(!path.length)throw Error("initial discriminant search exhausted");const prev=path.pop(),prevN=prev.link.n;(bans[prevN]??=[]).push(prev.link.q);current=BigInt(prevN);await save(path,bans,false);since=0}
 }
}
module.exports={resumeChain};
if(require.main===module){
 const [input,file]=process.argv.slice(2);const state=fs.existsSync(file)?JSON.parse(fs.readFileSync(file,"utf8")):{subject:input,path:[],bans:{}};
 if(state.subject!==input)throw Error("root mismatch");
 resumeChain(input,state.path,state.bans,async(path,bans,done)=>{const next=file+".tmp";fs.writeFileSync(next,JSON.stringify({subject:input,path,bans,done})+"\n");fs.renameSync(next,file);console.log(path.length,path.at(-1)?.link.q.length,done)}).catch(e=>{console.error(e);process.exitCode=1});
}

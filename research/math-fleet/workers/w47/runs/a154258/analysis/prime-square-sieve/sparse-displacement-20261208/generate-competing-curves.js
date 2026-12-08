const fs=require("node:fs"),path=require("node:path");
const reference=path.join(__dirname,"../../../six-spoke-shearer/reconstructed-inputs");
const cm=require(path.join(reference,"generate-226-elliptic-chain.js"));
const pock=require(path.join(reference,"nine-pocklington.js"));
function traceOrders(n,ds,primes){
  const rows=[],seen=new Set();
  for(const b of ds){const d=BigInt(b);
    for(const [t,v] of cm.cmRepresent(n,d)){
      let traces=[t];if(b===3)traces.push((t+3n*v)/2n,(t-3n*v)/2n);if(b===4)traces.push(2n*v);
      for(const x of traces)for(const sign of [1n,-1n]){
        const m=n+1n+sign*x,key=String(m);if(seen.has(key))continue;seen.add(key);
        let q=m;const fac=[];
        for(const h of primes){const z=BigInt(h);if(q%z===0n){let e=0;while(q%z===0n){q/=z;e++}fac.push([h,e])}}
        if(q>=n||q<=((cm.rootFloor(cm.rootFloor(n))+2n)**2n))continue;
        rows.push({D:b,t:String(t),v:String(v),m:key,factors:fac,q:String(q),prp:cm.probable(q)});
      }
    }
  }return rows;
}"use strict";
function build(root,cm,pock,options={}){
 const seen=new Set(),polys=new Map(),primes=cm.primeList(options.primeLimit||12000);
 const families=[cm.discriminants(300,6),cm.discriminants(1800,15),cm.discriminants(5000,26)];
 let visits=0;
 function search(n){
    if(seen.has(String(n))||visits>=(options.visits||60))return null;
    seen.add(String(n));visits++;
    if(options.elementary && n < 200000n){
       for(let d=2n;d*d<=n;d++)if(n%d===0n)return null;
       if(n<2n)return null;
       return {links:[],leaf:String(n),pocklington:{done:[String(n)],rows:{}}};
    }
    if(!options.elementary && n.toString().length<=55){
       const base=pock.construct([String(n)],options.rho||12000);
       if(base.done.length===1){pock.verifyPocklington(base);return {links:[],leaf:String(n),pocklington:base};}
    }
    const tried=new Set();
    for(const menu of families){
      const ds=menu.filter(x=>!tried.has(x));for(const d of ds)tried.add(d);
      const possible=traceOrders(n,ds,primes).filter(x=>x.prp && (!options.elementary || (BigInt(x.q)-1n)**2n>4n*n)).sort((a,b)=>a.q.length-b.q.length||a.D-b.D);
      for(const step of possible){
        const key=step.D;if(!polys.has(key))polys.set(key,cm.hilbertPoly(key));
        const link=cm.ellipticLink({...step,N:String(n)},polys.get(key));if(!link)continue;
        const tail=search(BigInt(step.q));
        if(tail)return {...tail,links:[link,...tail.links]};
      }
    }
    return null;
 }
 const res=search(BigInt(root));return {result:res,visits};
}
if(typeof module!=="undefined")module.exports={build};


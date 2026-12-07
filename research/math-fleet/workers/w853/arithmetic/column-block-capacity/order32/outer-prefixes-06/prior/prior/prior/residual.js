"use strict";
function contains(p,q){return p.length<=q.length&&p.every((x,i)=>q[i]===x);}
function subtract(n,frontier,p){
 const next=[];for(const w of frontier){if(contains(p,w))continue;if(!contains(w,p)){next.push(w);continue;}let v=w;
  for(let j=w.length;j<p.length;j++){for(let d=1;d<n;d++)if(d!==p[j]&&!v.includes(d))next.push(v.concat(d));v=v.concat(p[j]);}}
 return next;
}
function unsettled(n,frontier,provedPrefixes,counter,cap,clearedShell){
 if(!Number.isInteger(n)||n<2||n>32||!Number.isInteger(cap)||!Number.isInteger(clearedShell)||clearedShell<0||clearedShell>=cap)throw Error("invalid residual parameters");
 let left=frontier.slice();for(const p of provedPrefixes)left=subtract(n,left,p);
 const root={children:new Map(),open:false},size=p=>counter.prefix(p,cap)-counter.prefix(p,clearedShell);
 let viable=0;for(const w of left){const count=size(w);if(count<0n)throw Error("negative count");if(count===0n)continue;viable++;
  let z=root,mask=0;for(const d of w){if(z.open||!Number.isInteger(d)||d<1||d>=n||mask&(1<<(d-1)))throw Error("invalid or overlapping original prefixes");mask|=1<<(d-1);if(!z.children.has(d))z.children.set(d,{children:new Map(),open:false});z=z.children.get(d);}
  if(z.open||z.children.size)throw Error("duplicate or non-disjoint original open prefixes");z.open=true;}
 function verdict(p){const seen=new Set();for(const d of p){if(!Number.isInteger(d)||d<1||d>=n||seen.has(d))throw Error("invalid query");seen.add(d);}
  let z=root;for(const d of p){if(z.open)break;z=z.children.get(d);if(!z)break;}
  if(z&&(z.open?size(p)>0n:z.children.size>0))return null;
  return p.every((d,i)=>d===i+1)?1:0;
 }
 return {verdict,viable};
}
function generator(api,fast,source,criterion,base,known,p,budget){
 const selector={seek(w){const prior=known(w);return prior===null?base.seek(w):{budgetReference:-1,priorEquality:prior};}};
 return criterion.generator(api,fast,source,selector)(p,budget);
}
function price(packet,actual,known){const prior=packet.cuts.filter(c=>c.budgetReference===-1),own=packet.cuts.filter(c=>c.budgetReference!==-1);
 const r=actual.check({...packet,cuts:own,open:packet.open.concat(prior.map(c=>c.prefix))});let evaluated=0n,equality=0n;
 for(const c of prior){const q=known(c.prefix);if(q===null||q!==c.priorEquality)throw Error("uncovered imported prefix");let f=1n;for(let j=2;j<=packet.n-1-c.prefix.length;j++)f*=BigInt(j);evaluated+=f;equality+=BigInt(q);}
 return {...r,strict:String(BigInt(r.strict)+evaluated-equality),identity:String(BigInt(r.identity)+equality),open:String(BigInt(r.open)-evaluated),imports:prior.length,importedMass:String(evaluated)};
}
module.exports={contains,subtract,unsettled,generator,price};
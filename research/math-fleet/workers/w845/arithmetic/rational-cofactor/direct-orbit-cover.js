"use strict";
// Independent integer implementation. Build possible orders of products by
// enumerating residues in Z/T, then certify impossibility by branching on
// a still-uncovered frequency order or a still-deficient parity class.
function directBound(T,spectrum,K){
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
 const ord=Array.from({length:T},(_,r)=>T/gcd(T,r)),ds=[...new Set(ord)].sort((a,b)=>a-b);
 const roots=ds.map(q=>ord.flatMap((v,i)=>v===q?[i]:[])),cost=roots.map(x=>x.length);
 const wanted=spectrum.filter(q=>q.present).map(q=>q.order),wi=new Map(wanted.map((q,i)=>[q,i]));
 const bits=ds.map((_,i)=>1n<<BigInt(i)),active=[],target=(1n<<BigInt(wanted.length))-1n;
 const pairs=[],opts=wanted.map(()=>[]);
 for(let i=0;i<ds.length;i++)for(let j=i;j<ds.length;j++){
  const seen=new Set();for(const x of roots[i])for(const y of roots[j])seen.add(ord[(x+y)%T]);
  const list=[...seen].filter(q=>wi.has(q)).map(q=>wi.get(q));
  const hits=list.reduce((a,k)=>a|(1n<<BigInt(k)),0n);
  if(!hits)continue;const p={i,j,hits,selected:bits[i]|bits[j]};pairs.push(p);for(const k of list)opts[k].push(p);
 }
 const required=[[1,21],[3,4],[5,1],[7,1],[9,1]];
 const mem=new Set();let checked=0,witness=null;
 function rec(mask,paid){
  if(mem.has(mask)||witness)return;mem.add(mask);checked++;
  const on=i=>(mask&bits[i])!==0n;let h=0n;
  for(const p of pairs)if((mask&p.selected)===p.selected)h|=p.hits;
  let best=null,parityGap=0,leastClass=null;
  for(const [m,min] of required){
   const set=ds.flatMap((q,i)=>{let part=q;while(part%2===0)part/=2;return part===m?[i]:[];});
   const phi=roots[ds.indexOf(m)].length;
   const miss=min*phi-set.reduce((a,i)=>a+(on(i)?cost[i]:0),0);
   if(miss<=0)continue;parityGap+=miss;
   const options=set.filter(i=>!on(i)&&cost[i]+paid<=K).map(i=>[bits[i],cost[i]]);
   if(!options.length)return;
   if(!leastClass||options.length<leastClass.length)leastClass=options;
  }
  if(paid+parityGap>K)return;
  for(let k=0;k<wanted.length;k++)if(!(h&(1n<<BigInt(k)))){
   const seen=new Set(),choices=[];
   for(const p of opts[k]){
    const extra=p.selected&~mask;if(seen.has(extra))continue;seen.add(extra);
    const c=(on(p.i)?0:cost[p.i])+(p.j===p.i||on(p.j)?0:cost[p.j]);
    if(c+paid<=K)choices.push([extra,c]);
   }
   if(!choices.length)return;
   if(!best||choices.length<best.length)best=choices;
  }
  if(!best)best=leastClass;
  if(!best){witness=ds.filter((_,i)=>on(i));return;}
  for(const [extra,c]of best)rec(mask|extra,paid+c);
 }
 rec(0n,0);return {K,checked,witness};
}
module.exports={directBound};
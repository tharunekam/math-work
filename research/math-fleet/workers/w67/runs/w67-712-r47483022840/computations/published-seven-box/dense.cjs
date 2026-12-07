'use strict';
const {range,choose,perm,tr,pos}=require('./box.cjs');
const V=range(6),triples=tr[6],pairs=choose(V,2),pairIndex=new Map(pairs.map((p,i)=>[p.join(','),i]));
const group=perm(V).map(p=>({tri:triples.map(t=>pos(6,t.map(i=>p[i]))),pair:pairs.map(q=>pairIndex.get(q.map(i=>p[i]).sort((a,b)=>a-b).join(',')))}));
function relabel(m,map){let z=0;while(m){const t=m&-m;z|=1<<map[31-Math.clz32(t)];m^=t}return z}
const cap=choose(V,4).map(v=>choose(v,3).reduce((s,q)=>s|1<<pos(6,q),0));
const triLinks=triples.map(e=>choose(e,2).reduce((s,p)=>s|1<<pairIndex.get(p.join(',')),0));
const count=new Uint8Array(1<<20);for(let i=1;i<count.length;i++)count[i]=count[i>>1]+(i&1);
const old=triples.map(e=>2**pos(7,e)),extra=pairs.map(e=>2**pos(7,[...e,6]));
const oldInc=V.map(v=>triples.reduce((s,e,i)=>e.includes(v)?s|1<<i:s,0)),newInc=V.map(v=>pairs.reduce((s,e,i)=>e.includes(v)?s|1<<i:s,0));
function census(minimum,maximum=35,visit=null){
  const visited=new Uint8Array(1<<20),rows=[],marked={},byTies={},labelled={};let parents=0,classes=0;
  for(let h=0;h<count.length;h++){
    if(visited[h]||cap.some(q=>(h&q)===q))continue;classes++;const size=count[h],aut=[];
    for(const g of group){const z=relabel(h,g.tri);visited[z]=1;if(z===h)aut.push(g.pair)}
    if(7*size<4*minimum)continue;parents++;
    const base=old.reduce((m,e,i)=>m+((h>>i)&1)*e,0),forbidden=triLinks.filter((_,i)=>(h>>i)&1),seen=new Uint8Array(1<<15);
    for(let m=0;m<(1<<15);m++){
      if(seen[m])continue;const E=size+count[m];if(E<minimum||E>maximum||forbidden.some(t=>(m&t)===t))continue;
      const degrees=V.map((_,i)=>count[h&oldInc[i]]+count[m&newInc[i]]);
      if(degrees.some(d=>E-d>size))continue;
      const orbit=new Set(aut.map(g=>relabel(m,g)));for(const z of orbit)seen[z]=1;
      const ties=1+degrees.filter(d=>E-d===size).length,mask=extra.reduce((s,e,i)=>s+((m>>i)&1)*e,base);
      const weight=720/aut.length*orbit.size;if(visit)visit(mask,E,ties,weight);else rows.push([mask,E,ties,weight]);
      (byTies[E]??=Array(8).fill(0))[ties]+=7*weight;marked[E]=(marked[E]||0)+1;
    }
  }
  for(const [k,a] of Object.entries(byTies))labelled[k]=a.reduce((s,v,i)=>s+(i?v/i:0),0);
  if(classes!==964||Object.values(labelled).some(n=>!Number.isInteger(n)))throw Error('invalid maximum-deletion count');
  return {minimum,classes,parents,marked,labelled,rows};
}
module.exports={census};

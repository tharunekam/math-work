"use strict";
const lib=require("./grouped-critical-core.cjs")();
function stress(lib) {
 let state=98273,tests=0,edges=0,single=0,grouped=0,tied=0;
 const next=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return state};
 const has=(m,j)=>(m&(1n<<BigInt(j)))!==0n;
 const models=[[0,98],[0,148],[1,104],[1,133],[2,74],[2,145]];
 for(const d of[3,4,5,6,7,8,12,15,20,29,43])for(let [phase,e]of models)for(let trial=0;trial<3;trial++){
  const G=lib.graph(d),K=3*d-1,n=K+8,owner=G.map((_,i)=>i<K?i%3===phase:Boolean(e&(1<<(i-K))));
  const w=G.map((_,i)=>trial===0?1:trial===1?1+next()%3:1+next()%17);
  const a=w.reduce((s,v,i)=>s+(owner[i]?v:0),0);
  const price=G.map(m=>w.reduce((z,u,j)=>z+(owner[j]&&has(m,j)?u:0),0));
  const tags=price.map((n,i)=>owner[i]?'i':2*n<a?'l':2*n>a?'h':'t');
  const runs=[];for(let k=0;k<d-1;k++){let tag=tags.slice(3*k,3*k+3).join('');const r=runs.at(-1);
   if(r&&r.tag===tag)r.h++;else runs.push({tag,start:k,h:1});}
  if(runs.filter(q=>!q.tag.includes('t')).length>3||runs.filter(q=>q.tag.includes('t')).length>2)throw Error('too many intervals');
  const map=[],pooled=new Set;let q=0;
  for(const {start,h,tag}of runs){
   if(h>1&&tag.includes('t'))throw Error('pooled actual tie');
   if(h<=2){for(let i=start;i<start+h;i++)map[i]=q++;}
   else{map[start]=q++;pooled.add(q);for(let i=start+1;i<start+h-1;i++)map[i]=q;q++;map[start+h-1]=q++;}
  }
  map[d-1]=q++;if(q>12)throw Error('compression too long');
  const k=3*q-1,H=lib.graph(q),safe=H.slice(),totals=H.map(()=>0),reducedI=H.map((_,i)=>i<k?i%3===phase:Boolean(e&(1<<(i-k))));
  for(const b of pooled){safe[3*b]|=1n<<BigInt(3*b+2);safe[3*b+2]|=1n<<BigInt(3*b);}
  const phi=G.map((g,i)=>i<K?3*map[Math.floor(i/3)]+i%3:k+i-K);
  for(let i=0;i<n;i++){if(owner[i]!==reducedI[phi[i]])throw Error('lost owner');totals[phi[i]]+=w[i];}
  const rp=H.map(m=>totals.reduce((s,z,j)=>s+(reducedI[j]&&has(m,j)?z:0),0));
  for(let i=0;i<n;i++){
   const j=phi[i],isin=j<k&&pooled.has(Math.floor(j/3));
   if(!isin&&price[i]!==rp[j])throw Error('fixed original price changed');
   if(!owner[i]){
    const sign=2*rp[j]<a?'l':2*rp[j]>a?'h':'t';
    if(tags[i]!==sign)throw Error('synthetic price lost sign');
    if(sign==='t'){if(isin)throw Error('nonliteral tie');tied++;}
    if(isin)grouped++;else single++;
   }
   for(let l=0;l<n;l++)if(has(G[i],l)){
    if(!has(safe[j],phi[l]))throw Error('missing original edge in conservative graph');edges++;
   }
  }tests++;
 }
 return {physical_weightings:tests,original_positive_ordered_edges:edges,retained_outside_prices_checked:single,grouped_outside_signs_checked:grouped,literal_ties_checked:tied,indices:[3,4,5,6,7,8,12,15,20,29,43],all_six_exterior_masks:true};
}
process.stdout.write(JSON.stringify(stress(lib),null,2)+"\n");

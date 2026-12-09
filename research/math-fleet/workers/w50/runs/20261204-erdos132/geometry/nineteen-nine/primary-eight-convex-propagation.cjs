'use strict';
const {make:makeBisectors}=require('./common-planar-bisectors.cjs');
const {make:makeStars}=require('./acute-spoke-order.cjs');
const {rangeProp}=require('./fast-range-prop.cjs');
const {congruentFrames}=require('./fast-congruent-frames.cjs');
const {kalmanson}=require('./convex-common-length-gaps.cjs');
const {make:rankModel}=require('./primary-eight-common-ranks.cjs');
function setup(n,D,L){
 const id=Array.from({length:n},()=>[]);let count=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=count++;
 const top=new Set(D.map(([a,b])=>id[a][b])),second=new Set(L.map(([a,b])=>id[a][b]));
 const outer=Array.from({length:8},(_,j)=>j),rank=rankModel(n,D,L);
 function combined(orders,rim,known=new Map()){
  const stars=makeStars(n,L,known);
  const convex=[outer,...orders],circuits=makeBisectors(n,[...convex,rim]),maps=convex.map((o,i)=>{
   const cols=[],edges=[],set=i?second:top,k=i?8:9,cap=i?7:10;
   for(let a=0;a<o.length;a++)for(let b=a+1;b<o.length;b++){
    const e=id[o[a]][o[b]];cols.push(e);if(set.has(e))edges.push([a,b]);}
   return {cols,edges,n:o.length,grade:congruentFrames(arg=>rangeProp(arg,cap,k),cap,k),length:kalmanson(o.length,k,false)};
  });
  function prop(seed){
   let dom=seed?seed.slice():null;const reasons={frame:0,bisector:0,stars:0};
   for(;;){
    const p=rank.propagate(orders,false,dom);if(!p.ok)return p;dom=p.dom;
    let changed=false;
    for(const m of maps){
     const d=m.cols.map(i=>dom[i]),r=m.grade({m:m.n,w:m.edges,seed:d});if(!r.ok)return r;
     const monge=m.length(r.domains);if(!monge.ok)return monge;
     for(let i=0;i<d.length;i++)if(d[i]!==r.domains[i]){dom[m.cols[i]]=r.domains[i];changed=true;reasons.frame++;}
    }
    const st=stars.propagate(dom);if(!st.ok)return st;if(st.changed){changed=true;reasons.stars++;}
    const bis=circuits(dom);if(!bis.ok)return bis;if(bis.changed){changed=true;reasons.bisector+=bis.updates;}
    if(!changed){const r=rank.propagate(orders,true,dom);return {...r,reasons};}
   }
  }
  return prop;
 }
 return combined;
}
module.exports={setup};

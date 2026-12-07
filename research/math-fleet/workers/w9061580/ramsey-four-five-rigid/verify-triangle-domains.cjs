'use strict';
const {vertices}=require('./verify-minimum-deficit.cjs');
const prepared=new WeakMap;
function geometry(P) {
  const cached=prepared.get(P);if(cached)return cached;
  function side(g,tab,other,isA) {
    return g.map(mask=>{
      const nb=vertices(mask);
      return {nb,base:tab.edges[mask]+(isA?nb.length:0),
        limits:nb.map(j=>tab.pop[mask&g[j]]+(isA?1:0)),other};
    });
  }
  const data=[side(P.A,P.ta,P.tb,true),side(P.B,P.tb,P.ta,false)];prepared.set(P,data);return data;
}
function reduceTriangles(P,rs,cs) {
  const data=geometry(P),dom=[rs.slice(),cs.slice()];
  for(;;){
    let changed=false;
    // A bit permitted by a row must also be permitted by the opposite column.
    for(let side=0;side<2;side++) {
      const here=dom[side],there=dom[1-side],on=Array(here.length).fill(0),off=Array(here.length).fill(0);
      const universe=(1<<here.length)-1;
      for(let j=0;j<there.length;j++) {
        let all=universe,any=0;
        for(const word of there[j]){all&=word;any|=word}
        for(const i of vertices(all))on[i]|=1<<j;
        for(const i of vertices(universe&~any))off[i]|=1<<j;
      }
      for(let i=0;i<here.length;i++) {
        const {nb,base,limits,other}=data[side][i];
        const keep=here[i].filter(word=>{
          if((word&on[i])!==on[i]||(word&off[i]))return false;
          const target=15-base-other.edges[word];if(target<0)return false;
          const bound=(1<<(target+1))-1;
          let possible=1;
          for(let k=0;k<nb.length;k++) {
            let weights=0;
            for(const partner of here[nb[k]]) {
              const overlap=word&partner,weight=other.pop[overlap],lambda=limits[k]+weight;
              if(lambda>=1&&lambda<=4&&!other.edges[overlap])weights|=1<<weight;
            }
            let next=0;
            for(let m=weights;m;m&=m-1)next|=possible<<(31-Math.clz32(m&-m));
            possible=next&bound;
            if(!possible)return false;
          }
          return (possible>>target&1)!==0;
        });
        if(!keep.length)return false;
        if(keep.length<here[i].length){here[i]=keep;changed=true}
      }
    }
    if(!changed)return {rows:dom[0],cols:dom[1]};
  }
}
module.exports={reduceTriangles};
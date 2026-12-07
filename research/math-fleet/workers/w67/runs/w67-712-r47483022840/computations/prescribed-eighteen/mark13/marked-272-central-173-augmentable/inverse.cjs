'use strict';
const {system}=require('./restoration.cjs'),{registry,lattice}=require('./physical.cjs');
function inverseRepair(words){
  const K=lattice(15),reg=registry(K),st={parents:0,markedChoices:0,degreeCandidates:0,swaps:0,missingRootEdges:0,physical:0},cases=[];
  for(let id=0;id<words.length;id++){
    const w=words[id],g=system(15,w);st.parents++;
    for(const r of [0,1]){
      if(g.degree[r]!==53||g.degree[1-r]!==56||g.codeg[0][1]!==11)continue;st.markedChoices++;
      if(Array.from(g.degree).some((d,v)=>v!==r&&d<54))continue;st.degreeCandidates++;
      for(const t of g.points){if(t[0]<2)continue;const m=(1<<t[0])|(1<<t[1])|(1<<t[2]);for(const k of t){
        if(g.degree[k]<55)continue;st.swaps++;const p=m^(1<<k),a=p|(1<<r);if(g.bits[a])continue;st.missingRootEdges++;
        const[u,v]=t.filter(i=>i!==k);
        if(!g.bits[(1<<r)|(1<<u)|(1<<k)]||!g.bits[(1<<r)|(1<<v)|(1<<k)])continue;
        if(g.bits[(1<<(1-r))|p]&&g.bits[(1<<(1-r))|(1<<u)|(1<<k)]&&g.bits[(1<<(1-r))|(1<<v)|(1<<k)])continue;
        const h=Uint8Array.from(w,Number);h[K.index[m]]=0;h[K.index[a]]=1;
        if(K.other[K.index[a]].some(q=>q.every(x=>h[x])))continue;
        const target=system(15,h.join(''));if(target.points.length!==272||target.codeg[0][1]!==11||Math.min(...target.degree)!==54)throw Error('repair count');
        if(h.some((v,i)=>v&&K.other[i].some(q=>q.every(j=>h[j]))))throw Error('repair tetrahedron');
        st.physical++;const [fresh,c]=reg.insert(h);cases.push([id,r,t,k,c]);}
      }
    }
  }
  return{st,cases,words:reg.words.map(w=>w.join(''))};
}
module.exports={inverseRepair};

'use strict';
const {lattice,registry}=require('./physical.cjs');
function twoEdgeBoundary(words){
 const K=lattice(16),R=registry(K),inputs=words.map(s=>Uint8Array.from(s,Number));for(const w of inputs)R.insert(w);
 const root=K.triples.map(m=>(m&3)===3?1:0),st={parents:words.length,single:0,double:0,oldDeletePairs:0,tested:0,physical:0,oneEdgeConnected:0},operations=[];
 for(const [id,w]of inputs.entries()){
  const single=Array.from({length:w.length},()=>[]),byPair=new Map,inc=Array(w.length);let tRows=[];
  for(let t=0;t<w.length;t++)if(!w[t]){
    const bad=[];for(const c of K.other[t])if(c.every(j=>w[j])){bad.push(c);if(bad.length>2)break;}if(!bad.length)throw Error('input is augmentable');
    if(bad.length===1){st.single++;if(root[t])throw Error('a unique blocker would realize codegree 12');inc[t]=bad;for(const d of bad[0])single[d].push(t);}
    if(bad.length===2){st.double++;inc[t]=bad;tRows.push(t);for(const a of bad[0])for(const b of bad[1]){const key=Math.min(a,b)*560+Math.max(a,b);if(!byPair.has(key))byPair.set(key,[]);byPair.get(key).push(t);}}
  }
  for(const t of tRows)for(const x of inc[t][0])for(const y of inc[t][1]){
    const key=Math.min(x,y)*560+Math.max(x,y);st.oldDeletePairs++;const companion=[...new Set([...single[x],...single[y],...byPair.get(key)])];for(const u of companion){
      if(u===t||(inc[u].length===2&&u<t)||root[u]+root[t]!==root[x]+root[y])continue;
      if(inc[u].length===1&&inc[u][0].some(d=>(d===x||d===y)&&root[d]===root[u])){st.oneEdgeConnected++;continue;}
      st.tested++;const b=w.slice();b[x]=b[y]=0;b[t]=b[u]=1;if(K.other[t].some(r=>r.every(j=>b[j]))||K.other[u].some(r=>r.every(j=>b[j])))continue;
      st.physical++;const [fresh,q]=R.insert(b);if(fresh)operations.push([id,x,y,t,u,q]);
    }
  }
 }
 return{st,words:R.words.slice(words.length).map(x=>x.join('')),operations};
}
module.exports={twoEdgeBoundary};

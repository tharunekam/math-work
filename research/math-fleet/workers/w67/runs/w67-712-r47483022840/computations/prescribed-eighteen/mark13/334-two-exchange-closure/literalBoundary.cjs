'use strict';
const {lattice,registry}=require('./physical.cjs');
function literalBoundary(words){const K=lattice(16),R=registry(K),old=words.map(w=>Uint8Array.from(w,Number));for(const w of old)R.insert(w);if(R.words.length!==words.length)throw Error('non-disjoint representatives');
 const st={parents:words.length,eligible:0,insertedPairs:0,removedPairs:0,physicalMoves:0,links:0,fresh:0},adj=[];
 for(const[id,w]of old.entries()){const pos=[],neg=[];for(let t=0;t<560;t++)if(w[t])pos.push(t);else{const bs=K.other[t].filter(c=>c.every(j=>w[j]));if(!bs.length)throw Error('augmentable');if(bs.length<=2)neg.push([t,bs]);}st.eligible+=neg.length;const targets=new Set;
 for(let a=0;a<neg.length;a++)for(let b=0;b<a;b++){st.insertedPairs++;const [i,one]=neg[a],[j,two]=neg[b],cs=one.concat(two),marks=Number((K.triples[i]&3)===3)+Number((K.triples[j]&3)===3),seen=new Set;
 for(const x of cs[0]){const gap=cs.filter(c=>!c.includes(x));const choices=gap[0]||pos;for(const y of choices){if(y===x||gap.some(c=>!c.includes(y)))continue;const key=Math.min(x,y)*560+Math.max(x,y);if(seen.has(key))continue;seen.add(key);st.removedPairs++;
  if(Number((K.triples[x]&3)===3)+Number((K.triples[y]&3)===3)!==marks)continue;
  const q=w.slice();q[x]=q[y]=0;q[i]=q[j]=1;if(K.other[i].some(c=>c.every(h=>q[h]))||K.other[j].some(c=>c.every(h=>q[h])))continue;
  st.physicalMoves++;const [fresh,t]=R.insert(q);if(fresh)st.fresh++;targets.add(t);
 }}
 }st.links+=targets.size;adj.push([...targets].sort((a,b)=>a-b));}
 for(let i=0;i<adj.length;i++)for(const j of adj[i])if(!adj[j]?.includes(i))throw Error('two-edge arcs asymmetric or roster not closed');return{st,adj};
}module.exports={literalBoundary};
'use strict';
const A=require('./words.js'),G=require('../centered-square/affine-words.js');
function build(){const H=new Map();for(const w of A.words()){const l=G.rref(A.eq(A.K,A.K[1],w));if(!l||l.length!==1)continue;const s=G.section(l);if(!A.admissible(s,A.K.map(v=>G.pull(v,s))))continue;const k=l[0][1].join();if(!H.has(k))H.set(k,{q:l[0][1],w:[]});H.get(k).w.push(w);}
 const hs=[...H.values()],seen=new Set(),rows=[],count=[0,0,0,0,0],wide=[0,0,0,0,0];function go(l){const id=l.map(q=>q[1].join()).join('|');if(seen.has(id))return;seen.add(id);const s=G.section(l),L=A.K.map(p=>G.pull(p,s));if(!A.admissible(s,L))return;
 const w=[],next=[];for(const a of hs){const q=G.pull(a.q,s);if(q.every(x=>!x))w.push(...a.w);else if(q.slice(1).some(v=>!!v))next.push(a.q);}
 const cap=Array(8).fill(0);for(const u of w)cap[u.r]+=2;const upper=cap.reduce((n,x,i)=>n+Math.min(x,i<2?2:4),0);count[l.length]++;if(upper>=12){wide[l.length]++;rows.push({l,s,L,w,upper});}
 for(const q of next){const t=G.rref([...l.map(e=>e[1]),q]);if(t)go(t);}}
 for(const h of hs)go(G.rref([h.q]));return {planes:hs.length,count,wide,rows};}
module.exports={build};if(require.main===module){const r=build();console.log(JSON.stringify({...r,rows:r.rows.map(z=>[z.l.map(v=>v[1].map(String)),z.w.length,z.upper])}));}

'use strict';
const S=require('./exceptional-replay.js'),G=require('../centered-square/affine-words.js'),A=require('./words.js'),F=require('./faces.js'),R=require('../four-six-ruler/double-real.js');
function orbit(n){const p=Array.from({length:n},(_,i)=>i);function perm(xs){return xs.length?xs.flatMap(j=>perm(xs.filter(i=>i!==j)).map(v=>[j,...v])):[[]];}return perm(p);}
function run(index){const {weak,Z,perp,host}=S.setup(index);if(!Z)return {index,empty:true};const banks=[...weak.values()],hs=banks.filter(q=>q.l.length),all=banks.filter(q=>!q.l.length).flatMap(q=>q.w),saw=new Set(),st={count:[0,0,0,0,0],wide:[0,0,0,0,0],curves:0,products:0,pairs:0,univariate:0},hits=[],large=[],bank=R.realBank(),perm=orbit(Z.unknown);
 function visit(l){const id=l.map(q=>q[1].join()).join('|');if(saw.has(id))return;saw.add(id);const z=S.section(Z,l);if(!A.admissible(z.s,z.L)||z.L.some(q=>q.slice(1).every(v=>!v)&&q[0]<=0n))return;
 const shift=Z.dim-Z.unknown+1;for(const pi of perm){const moved=l.map(([,q])=>[...q.slice(0,shift),...pi.map(i=>q[shift+i])]),r=G.rref(moved);saw.add(r.map(q=>q[1].join()).join('|'));}
 const w=[...all],next=[];for(const a of hs){const r=G.rref([...l.map(v=>v[1]),a.l[0][1]]);if(!r)continue;if(r.length===l.length)w.push(...a.w);else next.push(r);}
 const cap=Array(8).fill(0);for(const a of w)cap[a.r]+=perp?4:2;const upper=cap.reduce((n,x,i)=>n+Math.min(x,i<2?2:4),0);st.count[l.length]++;if(upper>=12){st.wide[l.length]++;const h=[];if(z.s.free.length>2)large.push({id,words:w.length,upper});else F.solve(z,w,bank,st,h);if(h.length)hits.push({id,h});}
 for(const q of next)visit(q);}visit([]);return {index,planes:hs.length,free:all.length,st,hits,large};}
module.exports={run};if(require.main===module)console.log(JSON.stringify(run(+process.argv[2])));

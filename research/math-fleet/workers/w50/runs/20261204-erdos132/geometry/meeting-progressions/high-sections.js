'use strict';
const S=require('./shapes.js'),M=require('./observers.js'),G=require('../centered-square/affine-words.js'),L=require('./low-sections.js'),F=require('../unequal-antipodal-frames/faces.js');
const fixed=p=>p.slice(1).every(v=>!v),perm=p=>p.length?p.flatMap(i=>perm(p.filter(k=>k!==i)).map(q=>[i,...q])):[[]],key=l=>l.map(q=>q[1].join()).join('|');
function feasible(s){if(s.L.some(q=>fixed(q)&&q[0]<=0n)||new Set(s.L.map(q=>q.join())).size!==8||fixed(s.T)&&(s.T[0]<=0n||!s.mixed&&s.T[0]>s.D)||s.mixed&&fixed(s.C)&&s.C[0]<0n||fixed(s.T)&&fixed(s.C)&&s.C[0]*s.C[0]>=s.T[0]*s.D)return false;return true;}
function sections(seed){const count=8-seed.k,perms=perm(Array.from({length:count},(_,i)=>i)),offset=seed.dim-count+1,by=new Map();for(const a of M.measurements(seed))if(!fixed(a.v))by.set(a.v.join(),a.v);const H=[...by.values()],seen=new Set(),leaves=[],wide=[];
 function go(l){const id=key(l);if(seen.has(id))return;seen.add(id);const s=M.restrict(seed,l);if(!feasible(s))return;
  for(const pi of perms)if(pi.some((v,i)=>v!==i)){const rr=G.rref(l.map(([,q])=>[...q.slice(0,offset),...pi.map(i=>q[offset+i])]));seen.add(key(rr));}
  if(s.dim<=2){leaves.push(l);return;}const rows=M.measurements(s).filter(a=>a.v.every(v=>!v)).map(a=>a.tag),w=M.words(rows,s.cap);if(w.upper>=12)wide.push({l,w:w.out,upper:w.upper});
  for(const h of H){const r=G.rref([...l.map(e=>e[1]),h]);if(r&&r.length>l.length)go(r);}}
 go([]);return {H:H.length,leaves,wide};}
function run(m,i,a,b){const seed=S.classify(m)[i].seed,T=sections(seed),st={shapes:0,feasible:[0,0,0],vertices:0,positive:0,curves:0,products:0,pairs:0,univariate:0},hits=[],bank=S.rootBank();
 for(let k=a;k<Math.min(b,T.leaves.length);k++){const s=M.restrict(seed,T.leaves[k]),h=[];st.shapes++;L.runSeed(s,bank,st,h);if(h.length)hits.push({k,h});}
 return {m,i,a,b:Math.min(b,T.leaves.length),leaves:T.leaves.length,wide:T.wide.map(v=>({id:key(v.l),words:v.w.length,upper:v.upper})),st,hits};}
module.exports={feasible,sections,run};if(require.main===module)console.log(JSON.stringify(run(process.argv[2]==='mixed',+process.argv[3],+process.argv[4],+process.argv[5])));

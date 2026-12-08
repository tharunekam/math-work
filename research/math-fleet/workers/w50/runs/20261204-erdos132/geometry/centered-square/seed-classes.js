'use strict';
const G=require('./affine-words.js'),P=require('../six-higher-model-nine-projection.js'),F=require('./full-seed.js');
const K=Array.from({length:8},(_,i)=>[i<3?[1n,2n,4n][i]:0n,...Array.from({length:5},(_,j)=>i===3+j?1n:0n)]);
function permutations(){const all=[];function p(a,b){if(!b.length)all.push(a);else for(const j of b)p([...a,j],b.filter(k=>j!==k));}p([0,1,2],[3,4,5,6,7]);return all;}
const perms=permutations(),name=w=>w.r+'|'+w.p.map(v=>v.join()).join('/'),cmp=(a,b)=>a[0]-b[0]||a[1]-b[1],move=(w,p)=>({r:p[w.r],diag:w.diag,p:w.p.map(z=>z.map(i=>p[i]).sort((a,b)=>a-b)).sort(cmp)}),
 used=w=>new Set([w.r,...w.p.flat()].filter(i=>i>=3)).size;
function reps(words,group){const seen=new Set(),out=[];for(const w of words){const k=name(w);if(seen.has(k))continue;out.push(w);for(const p of group)seen.add(name(move(w,p)));}return out;}
function initial(maxFresh=4){const words=G.types().filter(w=>w.r!==0&&used(w)<=maxFresh),singles=reps(words,perms),pairs=[];
 for(const a of singles){const stab=perms.filter(p=>name(move(a,p))===name(a));for(const b of reps(words.filter(w=>w.r!==a.r&&used(w)<=used(a)),stab)){
  const l=G.rref([...G.affine(K,a),...G.affine(K,b)]);if(!l)continue;const s=G.section(l),L=K.map(p=>G.pull(p,s));if(L.some(v=>v.every(t=>!t))||new Set(L.map(G.key)).size!==8)continue;
  pairs.push({a,b,l,s,L});}}
 return {words,singles,pairs};
}
function summary(){const q=initial(),summary={};for(const c of q.pairs){const k=[used(c.a),used(c.b),c.l.length].join();summary[k]=(summary[k]||0)+1;}
 return {words:q.words.length,singles:q.singles.length,pairs:q.pairs.length,summary};}
module.exports={K,perms,name,move,used,reps,initial,summary};
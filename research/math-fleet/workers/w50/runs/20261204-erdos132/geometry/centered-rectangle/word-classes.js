'use strict';
const G=require('../centered-square/affine-words.js'),A=require('../centered-square/seed-classes.js');
const fixed=[1,3,4],variable=[[1n,0n,0n,0n,0n,0n],[4n,0n,0n,0n,0n,0n],[2n,-2n,0n,0n,0n,0n],[2n,2n,0n,0n,0n,0n]];
const free=(place)=>[0n,...Array.from({length:5},(_,i)=>i===place?1n:0n)],K=variable.concat(Array.from({length:4},(_,i)=>free(i+1))),Kh=fixed.map(n=>[BigInt(n),0n,0n,0n,0n,0n]).concat(Array.from({length:5},(_,i)=>free(i)));
function axis(){const W=[];for(let r=1;r<8;r++)for(let v=0;v<8;v++)for(let a=0;a<8;a++)for(let b=a+1;b<8;b++)if(a!==v&&b!==v){const p=[[v,v],[a,b]].sort((j,k)=>j[0]-k[0]||j[1]-k[1]);W.push({r,p,diag:false,axis:true});}return W;}
function setup(hex=false){
 const base=hex?3:4,seed=hex?Kh:K,perms=A.perms.filter(p=>hex||p[3]===3),use=w=>new Set([w.r,...w.p.flat()].filter(i=>i>=base)).size,
 words=[...G.types().filter(w=>w.r!==0),...axis()].filter(w=>use(w)<=8-base),singles=A.reps(words,perms),pairs=[];
 for(const a of singles){const stab=perms.filter(p=>A.name(A.move(a,p))===A.name(a));for(const b of A.reps(words.filter(w=>w.r!==a.r&&use(w)<=use(a)),stab)){
  const l=G.rref([...G.affine(seed,a),...G.affine(seed,b)]);if(!l)continue;const s=G.section(l),L=seed.map(k=>G.pull(k,s));
  if(L.some(k=>k.every(v=>!v))||new Set(L.map(G.key)).size!==8)continue;
  if(!hex){const c=s.forms[0];if(c.slice(1).every(v=>!v)&&(c[0]<=0n||c[0]>=s.D||2n*c[0]===s.D))continue;}
  pairs.push({a,b,l,s,L});}}
 return {hex,seed,perms,words,singles,pairs};}
function summary(hex=false){const a=setup(hex),ranks={};for(const q of a.pairs)ranks[q.l.length]=(ranks[q.l.length]||0)+1;return {hex,words:a.words.length,singles:a.singles.length,pairs:a.pairs.length,ranks};}
module.exports={K,Kh,axis,setup,summary};
'use strict';
const G=require('../centered-square/affine-words.js');
const K=[[1,0,0,0,0],[0,1,0,0,0],[4,0,0,0,0],[0,4,0,0,0],[1,1,-2,0,0],[1,1,2,0,0],[0,0,0,1,0],[0,0,0,0,1]].map(v=>v.map(BigInt));
function words(){const out=[];for(let r=0;r<8;r++)for(let a=0;a<8;a++)for(let b=a;b<8;b++)for(let i=0;i<8;i++)for(let j=i;j<8;j++)if(a!==b||i!==j)out.push({r,p:[[a,b],[i,j]]});return out;}
const key=G.key,cmp=(a,b)=>a-b;
function swap(w){const move=i=>i===6?7:i===7?6:i;return {r:move(w.r),p:w.p.map(q=>q.map(move).sort(cmp))};}
const name=w=>w.r+'|'+w.p.map(key).join('/'),uses=w=>new Set([w.r,...w.p.flat()].filter(i=>i>=6)).size;
function eq(seed,t,w){const [[a,b],[c,d]]=w.p,r=seed[w.r];return [G.sub(G.add(seed[a],seed[b]),G.sc(G.add(r,seed[0]),2)),G.sub(G.add(seed[c],seed[d]),G.sc(G.add(r,t),2))];}
function admissible(s,L){if(L.some(p=>p.every(x=>!x))||new Set(L.map(key)).size!==8)return false;const [t,b]=s.forms;if(t.slice(1).every(v=>!v)&&(t[0]<=0n||t[0]>=s.D))return false;if(b.slice(1).every(v=>!v)&&b[0]<0n)return false;return true;}
function first(){const pool=words(),seen=new Set(),out=[],rank={};for(const w of pool){if(seen.has(name(w)))continue;seen.add(name(w));seen.add(name(swap(w)));
 const l=G.rref(eq(K,K[1],w));if(!l)continue;const s=G.section(l),L=K.map(v=>G.pull(v,s));if(!admissible(s,L))continue;out.push({w,l,s,L});const k=[uses(w),l.length].join();rank[k]=(rank[k]||0)+1;}
 return {pool,out,rank};}
module.exports={K,words,swap,name,uses,eq,admissible,first};

'use strict';
const A=require('./words.js'),G=require('../centered-square/affine-words.js');const shape=A.K.slice(0,6).map(v=>v.slice(0,3));
function census(){const seen=new Set(),out=[];function go(l){const id=l.map(q=>q[1].join()).join('|');if(seen.has(id))return;seen.add(id);const s=l.length?G.section(l):{free:[1,2],D:1n,forms:[[0n,1n,0n],[0n,0n,1n]]},L=shape.map(q=>G.pull(q,s)),[T,C]=s.forms,k=new Set(L.map(G.key)).size;
 const fixed=p=>p.slice(1).every(v=>!v);if(fixed(T)&&(T[0]<=0n||T[0]>=s.D)||fixed(C)&&C[0]<0n||fixed(T)&&fixed(C)&&C[0]*C[0]>=s.D*T[0]||L.some(q=>fixed(q)&&q[0]<=0n))return;
 const next=[],classes=[];for(let i=0;i<6;i++){let n=L.findIndex(q=>G.key(q)===G.key(L[i]));classes.push(n);for(let j=0;j<i;j++){const t=G.sub(L[i],L[j]);if(!fixed(t))next.push(G.sub(shape[i],shape[j]));}}
 out.push({l,s,L,k,classes});for(const q of next){const r=G.rref([...l.map(e=>e[1]),q]);if(r)go(r);}}go([]);return out;}
function seed(z){const k=z.k,unknown=8-k,add=p=>[...p,...Array(unknown).fill(0n)],L=[];for(let i=0;i<6;i++)if(z.classes[i]===i)L.push(add(z.L[i]));for(let i=0;i<unknown;i++)L.push([...Array(z.s.free.length+1).fill(0n),...Array.from({length:unknown},(_,j)=>i===j?z.s.D:0n)]);return {L,T:add(z.s.forms[0]),C:add(z.s.forms[1]),D:z.s.D,k,unknown,dim:L[0].length-1,perp:z.s.forms[1].every(v=>!v)};}
module.exports={shape,census,seed};if(require.main===module){const r=census();console.log(JSON.stringify(r.map((z,i)=>({i,k:z.k,cut:z.l.map(q=>q[1].map(String)),classes:z.classes,vars:seed(z).dim})),null,2));}

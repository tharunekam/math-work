'use strict';
const A=require('./words.js'),G=require('../centered-square/affine-words.js'),X=require('./arrangement.js'),S=require('./exceptional.js'),F=require('./faces.js'),R=require('../four-six-ruler/double-real.js');
function permutes(ids){return ids.length?ids.flatMap(i=>permutes(ids.filter(n=>n!==i)).map(v=>[i,...v])):[[]];}
function nonempty(z){return !z.l.some(([,q])=>{const [a,t,b]=q,lo=a+(t<0n?t:0n)+(b<0n?b:0n),hi=a+(t>0n?t:0n)+(b>0n?b:0n);return lo>0n||hi<0n||(lo===0n||hi===0n)&&t!==0n;});}
function setup(index){const host=S.census()[index],Z=S.seed(host),{L,k,T,C,D,perp}=Z,move=permutes(Array.from({length:8-k},(_,j)=>k+j)),pool=[],first=[],seen=new Set(),weak=new Map();if(!nonempty(host))return {first,pool,weak,host,perp};
 for(const w of A.words()){if(perp&&w.p.some(([a,b])=>a===b))continue;const l=G.rref(A.eq(L,T,w));if(!l)continue;const z=section(Z,l);if(!A.admissible(z.s,z.L))continue;pool.push(w);
 if(l.length<2){const id=l.map(q=>q[1].join()).join('|');if(!weak.has(id))weak.set(id,{l,w:[]});weak.get(id).w.push(w);}
 if(seen.has(A.name(w)))continue;for(const m of move){const f=i=>i<k?i:m[i-k];seen.add(A.name({r:f(w.r),p:w.p.map(p=>p.map(f).sort((a,b)=>a-b))}));}
 first.push({w,...z});}return {host,Z,first,pool,weak,perp};}
function section(Z,l){const cut=l.length?G.section(l):{free:Array.from({length:Z.dim},(_,i)=>i+1),D:1n,forms:Array.from({length:Z.dim},(_,i)=>[0n,...Array.from({length:Z.dim},(_,j)=>i===j?1n:0n)])},f=q=>G.pull(q,cut),s={free:cut.free,D:Z.D*cut.D,forms:[f(Z.T),f(Z.C)]};return {l,s,L:Z.L.map(f),perp:Z.perp};}
function strong(index,start,end,bank=R.realBank()){const {first}=setup(index),rest={planes:[],lines:[],hits:[]},st={charts:0,planes:0,lines:0,wildLines:0,lineRoots:0,lineValid:0,lineMax:0,vertices:0,posRoots:0,normVertices:0,vertMax:0},gs={charts:0,curves:0,products:0,pairs:0,univariate:0};for(let i=start;i<Math.min(end,first.length);i++){
 const z=first[i];if(z.l.length!==2)continue;st.charts++;const c=X.chart(z);c.index=i;const flat=X.words(c.flat,z.perp);if(flat.cap>=12){gs.charts++;const h=[];F.solve(z,flat.out,bank,gs,h);if(h.length)rest.hits.push({i,h});}X.linearCells(c,bank,st,rest);X.vertices(c,st,rest);}
 return {index,start,end:Math.min(end,first.length),st,gs,rest};}
module.exports={nonempty,section,setup,strong};if(require.main===module){const [i,a,b]=process.argv.slice(2).map(Number);if(Number.isInteger(i))console.log(JSON.stringify(strong(i,a,b)));else for(let i=0;i<S.census().length;i++){const z=setup(i);console.log(i,z.first.length,z.weak.size,[...z.weak.values()].map(q=>q.l.length).filter(x=>!x).length);}}

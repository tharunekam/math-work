'use strict';
const T=require('./hex-three-radii.js'),Q=require('./hex-free-sections.js'),U=require('./one-free-label.js'),C=require('./hex-curve-grade.js'),A=require('./word-classes.js'),G=require('../centered-square/affine-words.js'),P=require('../four-six-ruler/observer-bank.js').P,
 D=require('../four-six-ruler/double-seed-projection.js'),R=require('../four-six-ruler/double-real.js'),W=require('../centered-square/seed-classes.js');
function chart(S,raw,words){const l=G.rref(raw);if(!l)return null;const s=G.section(l),L=S.seed.map(t=>G.pull(t,s));if(L.some(v=>v.every(x=>!x))||new Set(L.map(G.key)).size!==8)return null;const z={s,L,l};return T.feasible(z,words)?z:null;}
function line(z,bank){const moving=z.L.filter(p=>p[1]);if(moving.length===1){const L=z.L.filter(p=>!p[1]).map(v=>[v[0]]),t=bank.roots([-2n,1n])[0];return U.oneUnused(L,z.s.D,[z.s.D],true,t,bank);}
 return Q.line(z,bank);}
function plane(S,z,words,bank){
 const fixed=Q.freeTwo(z);if(fixed.hit)return {fixed,hits:['pair-only']};
 const all=[...S.words,...G.types(true)].filter(p=>p.r!==0),stab=S.perms.filter(p=>words.every(w=>W.name(w)===W.name(W.move(w,p)))),stats={rankFour:0,rankFive:0,roots:0,freeLines:0},hits=[],freeRows=[];
 for(const w of W.reps(all,stab)){const ws=[...words,w],q=chart(S,[...z.l.map(a=>a[1]),...G.affine(S.seed,w)],ws);if(!q)continue;
  if(q.l.length===3){if([w.r,...w.p.flat()].some(i=>z.L[i].slice(1).some(Boolean)))throw Error('new measured label used unconditionally on a plane');continue;}
  if(q.l.length===4)stats.rankFour++;else if(q.l.length===5)stats.rankFive++;else throw Error('bad plane rank');
  const v=T.scalar(q,ws,bank);stats.roots+=v.real;if(v.hits.length)hits.push({word:w,roots:v.hits});
  if(v.wild){stats.freeLines++;const o=line(q,bank);if(o.hits.length)hits.push({word:w,free:o.hits});freeRows.push({word:w,max:o.max});}
 }return {fixed,stats,freeRows,hits};}
function curve(z,p,bank){
 if(p.length===1||p.every(q=>q.length<=1)){const vertical=p.length===1,j=vertical?2:1,k=3-j,active=z.L.map((v,i)=>v[j]?i:-1).filter(i=>i>=0);
  if(active.length===1){const L=z.L.filter((v,i)=>i!==active[0]).map(v=>P.nztrim([v[0],v[k]])),poly=vertical?p[0]:p.map(q=>q[0]||'0');return bank.roots(poly.map(BigInt)).map(t=>({type:'one-free',...U.oneUnused(L,z.s.D,[z.s.D],true,t,bank)}));}}
 return C.gradeCurve(z,D.pack(p.map(v=>v.map(BigInt))),bank).map(x=>({type:'conic',...x}));}
function batch(S,records,start,end){const bank=R.realBank(),out=[];for(let j=start;j<end;j++){const x=records[j],base=S.pairs[x.index],ws=[base.a,base.b,x.w],q=chart(S,[...base.l.map(y=>y[1]),...G.affine(S.seed,x.w)],ws);
 if(!q||q.l.length!==x.rank)throw Error('source shape mismatch');
 const result=[];if(x.plane){if(x.rank===4)result.push({type:'free',...line(q,bank)});else if(x.rank===3)result.push({type:'plane',...plane(S,q,ws,bank)});else throw Error('unsupported dimension');}
 for(const p of x.c)result.push(...curve(q,p,bank));out.push({j,index:x.index,result});}return {start,end,out};}
module.exports={chart,line,plane,curve,batch};

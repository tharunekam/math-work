'use strict';
const A=require('./word-classes.js'),R=require('./radial-fields.js'),V=require('./rank-three.js'),U=require('./one-free-label.js'),F=require('../four-six-ruler/double-real.js'),B=require('../four-six-ruler/observer-bank.js');
function finish(S,four,three){const bank=F.realBank(),curves=[],planes=[],last=[],full=three.flatMap(v=>v.rows);
 if(four.hits.length||full.some(v=>v.hits.length||v.wild))throw Error('unresolved rank-three or four chart');
 for(const i of four.rank2){const z=S.pairs[i],ids=new Set([z.a.r,...z.a.p.flat(),z.b.r,...z.b.p.flat()]);if([...ids].some(j=>z.L[j].slice(1).some(Boolean))||z.s.forms[0].slice(1).some(Boolean))throw Error('moving rank-two pair');
  const M=R.context(z.s.D,[z.s.forms[0][0]],false),L=z.L.map(v=>[v[0]]);if([z.a,z.b].every(w=>R.norms({M,L},w).some(p=>!p.length)))throw Error('rank-two residual');planes.push(i);}
 const sample=bank.roots([-2n,1n])[0];for(const i of four.wild){const z=S.pairs[i];if(z.L.slice(0,7).some(p=>p[1])||z.s.forms[0][1]||z.L[7].join()!==[0n,z.s.D].join())throw Error('rank-four residual');
  last.push({i,...U.oneUnused(z.L.slice(0,7).map(v=>[v[0]]),z.s.D,[z.s.forms[0][0]],false,sample,bank)});}
 for(const v of full)for(const p of v.curves){const z=S.pairs[v.i];if(p.length!==1||z.L.slice(0,7).some(q=>q[2])||z.s.forms[0][2]||z.L[7].join()!==[0n,0n,z.s.D].join())throw Error('nonvertical angle family');
  for(const t of bank.roots(p[0].map(BigInt)))curves.push({i:v.i,root:t.I.map(String),...U.oneUnused(z.L.slice(0,7).map(q=>B.P.nztrim(q.slice(0,2))),z.s.D,B.P.nztrim(z.s.forms[0].slice(0,2)),false,t,bank)});}
 if(last.some(q=>q.hits.length)||curves.some(q=>q.hits.length))throw Error('possible centered rectangle');
 return {pairs:S.pairs.length,rankFour:four.stats,rankThree:four.rank3.length,rankTwo:planes,isolatedBivariate:full.reduce((n,v)=>n+v.boxes,0),unrestrictedEighth:last,algebraicEighth:curves};}
module.exports={finish};
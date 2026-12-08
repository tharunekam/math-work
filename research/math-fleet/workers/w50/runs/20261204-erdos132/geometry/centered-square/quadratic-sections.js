'use strict';
const A=require('./seed-classes.js'),G=require('./affine-words.js'),F=require('./full-seed.js'),P=require('../six-higher-model-nine-projection.js');
const scalarQ=(L,D,w)=>{const [[a,b],[c,d]]=w.p;return F.sub(F.add(F.sq(F.sub(L[a],L[b])),F.sq(F.sub(L[c],L[d]))),F.sc(L[w.r],16n*D));};
function grade(s,L,words){
 const polys=words.map(w=>scalarQ(L,s.D,w)).filter(p=>p.length);
 if(!s.free.length){if(polys.length)return {wild:false,real:0,valid:0,maxSigned:0,hits:[]};const z=F.gradeColor(L,s.D,{p:[0n,1n],I:[0n,0n]});return {wild:false,real:1,valid:z.possible?1:0,maxSigned:z.n,hits:z.hit?[{fixed:true}]:[]};}
 if(s.free.length!==1)throw Error('one free coordinate needed');if(!polys.length)return {wild:true};
 const g=polys.reduce(P.gcdZ,[]),roots=F.roots(g),hits=[];let valid=0,max=0;
 for(const t of roots){const z=F.gradeColor(L,s.D,t);if(z.possible)valid++;max=Math.max(max,z.n);if(z.hit)hits.push({p:t.p.map(String),I:t.I.map(String)});}
 return {wild:false,real:roots.length,valid,maxSigned:max,hits};
}
function pairs(){const q=A.initial(),byRank={},stats={sections:0,real:0,positive:0,maxSigned:0},unresolved=[],hits=[];
 for(const [i,z]of q.pairs.entries()){byRank[z.l.length]=(byRank[z.l.length]||0)+1;if(z.l.length<4){unresolved.push(i);continue;}
  stats.sections++;const r=grade(z.s,z.L,[z.a,z.b]);if(r.wild){unresolved.push(i);continue;}stats.real+=r.real;stats.positive+=r.valid;stats.maxSigned=Math.max(stats.maxSigned,r.maxSigned);if(r.hits.length)hits.push({i,hits:r.hits});}
 return {byRank,stats,unresolved,hits};
}
module.exports={scalarQ,grade,pairs};
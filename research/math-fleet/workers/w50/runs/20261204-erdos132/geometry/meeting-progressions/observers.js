'use strict';
const F=require('../centered-square/full-seed.js'),U=require('../unequal-antipodal-frames/metric.js'),G=require('../centered-square/affine-words.js'),S=require('./shapes.js'),B=require('../four-six-ruler/observer-bank.js'),V=require('../centered-rectangle/rank-three.js'),{add,sub,sc,mul}=F;
function Z(s){const enc=s.dim===2?V.encode:p=>B.P.nztrim(p.slice());return {...U.form(s.L.map(enc),s.D,enc(s.T),enc(s.C)),cap:s.cap,mixed:s.mixed};}
function admissible(f,eq,pos){const {L,D,T,C,H,mixed}=f;return pos(T)&&!eq(T)&&pos(H)&&!eq(H)&&(!mixed||eq(C)||pos(C))&&(mixed||eq(sub([D],T))||pos(sub([D],T)))&&L.every(q=>pos(q)&&!eq(q))&&!L.some((q,i)=>L.slice(0,i).some(p=>eq(sub(p,q))));}
function measurements(s){const Z=[],L=s.L;for(let r=0;r<8;r++)for(let h=0;h<2;h++)for(let i=0;i<8;i++){const e=h?s.T:[s.D,...Array(s.dim).fill(0n)];for(let j=0;j<8;j++){let v;if(h===0&&s.mixed)v=G.sub(G.add(L[i],L[j]),G.sc(G.add(L[r],e),2));else v=G.sub(G.add(G.add(L[j],L[r]),G.sc(L[i],-2)),G.sc(e,2));Z.push({v:G.canon(v),tag:[r,h,i]});}}
 return Z;}
function words(tags,cap){const arms=Array.from({length:8},()=>[new Set(),new Set()]);for(const [r,h,i]of tags)arms[r][h].add(i);const out=[];let upper=0;for(let r=0;r<8;r++){upper+=Math.min(cap[r],arms[r][0].size*arms[r][1].size);for(const i of arms[r][0])for(const j of arms[r][1])out.push([r,i,j]);}return {out,upper};}
function cell(f,ws,eq,pos){const tests=new Map(),sites=[],count=Array(8).fill(0);function put(p){const q=B.P.primitiveZ(p);if(q.length>1)tests.set(q.join(),q);}if(!admissible(f,eq,pos))return {hit:false,tests,n:0};
 for(const [r,i,j]of ws){const X=sub(add(f.L[r],[f.D]),f.L[i]),Y=sub(add(f.L[r],f.T),f.L[j]);if(eq(sub(sc(Y,f.D),mul(f.C,X)))||eq(sub(mul(f.T,X),mul(f.C,Y))))continue;const norm=sub(f.metric(X,Y),sc(mul(f.L[r],f.H),4n*f.D));if(!eq(norm)){put(norm);continue;}sites.push({r,X,Y});count[r]++;}
 if(count.reduce((n,x,i)=>n+Math.min(f.cap[i],x),0)<12)return {hit:false,tests,n:sites.length};
 const adj=[];for(let i=0;i<sites.length;i++){adj[i]=[];const a=sites[i];for(let j=0;j<i;j++){const b=sites[j],p=f.metric(sub(a.X,b.X),sub(a.Y,b.Y)),ds=f.L.map(q=>sub(p,sc(mul(q,f.H),4n*f.D)));adj[i][j]=ds.some(eq);if(!adj[i][j])for(const q of ds)put(q);}}
 return {hit:require('./incidence.js').clique(f,sites,adj,eq),tests,n:sites.length};}

function restrict(s,l){if(!l.length)return s;const cut=G.section(l),f=p=>G.pull(p,cut);return {...s,D:s.D*cut.D,L:s.L.map(f),T:f(s.T),C:f(s.C),dim:cut.free.length};}
module.exports={Z,admissible,measurements,words,cell,restrict};

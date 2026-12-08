'use strict';
const A=require('./seed-classes.js'),G=require('./affine-words.js'),F=require('./full-seed.js'),Q=require('./quadratic-sections.js'),
 B=require('../four-six-ruler/observer-bank.js'),D=require('../four-six-ruler/double-seed-projection.js'),{allResZ}=require('../six-higher-model-one-step-projection.js');
const {primitiveZ,divZ,gcdZ}=B.P;
function encoded(L){return L.map(([c,a,b])=>D.pack([[c,a],[b]].map(p=>B.P.nztrim(p))));}
function split(z){
 const L=encoded(z.L),f=Q.scalarQ(L,z.s.D,z.a),g=Q.scalarQ(L,z.s.D,z.b),invalid=L.slice();
 for(let i=0;i<L.length;i++)for(let j=0;j<i;j++)invalid.push(F.sub(L[i],L[j]));
 let p=f,q=g;for(const e of invalid){if(p.length)p=D.strip(p,e);if(q.length)q=D.strip(q,e);}
 if(p.length===1||q.length===1)return {curves:[],u:[],v:[]};
 if(!p.length&&!q.length)throw Error('both generic radial norms are tautological');
 const h=D.gcd(p,q),curves=h.length>1?[h]:[];
 if(!p.length||!q.length)return {curves,u:[],v:[]};if(h.length>1){p=divZ(p,h);q=divZ(q,h);}
 if(p.length<=1||q.length<=1)return {curves,u:[],v:[]};
 function project(f,g){let p=primitiveZ(allResZ(B.decode(f),B.decode(g)));if(!p.length)throw Error('unsplit curve');if(p.length===1)return [];return divZ(p,gcdZ(p,p.slice(1).map((v,i)=>v*BigInt(i+1))));}
 return {curves,u:project(p,q),v:project(D.swap(p),D.swap(q))};
}
function run(){const pairs=A.initial().pairs,rows=[];for(let i=0;i<pairs.length;i++){const z=pairs[i];if(z.l.length!==3)continue;const r=split(z);if(r.curves.length||r.u.length&&r.v.length)rows.push({i,curves:r.curves.map(p=>B.decode(p).map(v=>v.map(String))),u:r.u.map(String),v:r.v.map(String)});}
 return {rows};}
module.exports={encoded,split,run};
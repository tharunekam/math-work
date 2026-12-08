'use strict';
const A=require('./word-classes.js'),R=require('./radial-fields.js'),B=require('../four-six-ruler/observer-bank.js'),D=require('../four-six-ruler/double-seed-projection.js'),F=require('../centered-square/full-seed.js'),
 C=require('../four-six-ruler/low-intersections.js'),G=require('../four-six-ruler/double-real.js'),E=require('../four-six-ruler/real-field.js');
const encode=([c,a,b])=>D.pack([[c,a],[b]].map(B.P.nztrim));
function split(z,hex,bank,grade=true){
 const f=R.forms(z,hex,encode),{L,M}=f,aa=R.norms(f,z.a),bb=R.norms(f,z.b),ex=[...L,M.C,F.sub([M.a],M.C)];for(let i=0;i<8;i++)for(let j=0;j<i;j++)ex.push(F.sub(L[i],L[j]));
 const strip=p=>{if(!p.length)return [];for(const h of ex){p=D.strip(p,h);if(p.length<2)break;}return p;},cs=new Map(),points=new Map();let wild=false;
 for(let p of aa.map(strip))for(let q of bb.map(strip)){if(p.length===1||q.length===1)continue;if(!p.length&&!q.length){wild=true;continue;}
  const h=D.gcd(p,q);if(h.length>1)cs.set(h.join(),h);if(!p.length||!q.length)continue;const u=h.length>1?B.P.divZ(p,h):p,v=h.length>1?B.P.divZ(q,h):q;if(u.length<2||v.length<2)continue;
  const x=C.res(B.decode(u),B.decode(v)),y=C.res(B.decode(D.swap(u)),B.decode(D.swap(v)));if(x.length&&y.length)points.set([x,y].join('|'),{x,y});}
 let boxes=0,valid=0,max=0;const hits=[],X=[];for(const {x,y}of points.values()){X.push([x.map(String),y.map(String)]);if(!grade)continue;
  for(const u of bank.roots(x))for(const v of bank.roots(y)){boxes++;const eq=E.evaluator(u,v),pos=p=>G.at(p,u.I,v.I)[1]>0n,a=R.grade(L,M,eq,pos);if(a.valid)valid++;max=Math.max(max,a.n);if(a.hit)hits.push([u.I.map(String),v.I.map(String)]);}}
 return {wild,curves:[...cs.values()].map(h=>B.decode(h).map(p=>p.map(String))),points:X,boxes,valid,max,hits};
}
function batch(set,start,end){const bank=G.realBank(),rows=[];for(let i=start;i<end;i++){const z=set.pairs[i];if(z.l.length!==3)continue;const q=split(z,set.hex,bank);if(q.wild||q.curves.length||q.points.length)rows.push({i,...q});}return {hex:set.hex,start,end,rows};}
module.exports={encode,split,batch};
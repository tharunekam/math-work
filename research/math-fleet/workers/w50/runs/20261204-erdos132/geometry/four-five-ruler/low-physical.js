'use strict';
const F=require('./high-projection.js'),P=require('./low-projection.js'),R=require('../symmetric-ruler/rational-observers.js');
const {rootUnion}=require('../symmetric-ruler/low-projection.js'),{realField}=require('../symmetric-ruler/high-real-sections.js');
const {int,neg,over,radical}=require('../six-higher-model-nine-real-census.js'),{divide,dist}=require('../six-higher-model-one-real-intervals.js');
const nil=x=>x[0]<=0n&&x[1]>=0n,ratio=(a,b)=>b[0]>0n?divide(a,b):neg(divide(a,neg(b)));
function supports(){const s=P.projection(),union=rootUnion();if(s.max>=7)throw Error('generic host not excluded');for(const p of s.polys)for(const r of F.roots(p))union.include(r);
 return {rows:s.B.length,forms:s.vs.length,palettes:s.palettes,maximum:s.max,polynomials:s.polys.length,roots:union.values()};}
function tags(I){const a=I.map((_,i)=>i).sort((i,j)=>I[i][0]<I[j][0]?-1:I[i][0]>I[j][0]?1:0),out=[];let hi=null,group=-1;
 for(const i of a){if(hi===null||I[i][0]>hi){hi=I[i][1];group++;}else if(I[i][1]>hi)hi=I[i][1];out[i]=group;}return out;}
function grade(B,V,root){const f=realField(root),cache=new Map();
 function val(p){const k=R.key(p);if(!cache.has(k))cache.set(k,ratio(f.poly(p[0]),f.poly(p[1])));return cache.get(k);}
 const L=V.vs.map(val),col=tags(L),old=new Set(col.slice(0,5));if(old.size!==5)throw Error('unseparated old labels');
 const rows=[];for(const [i,v]of B.entries()){const x=val(v.x),h=val(v.h);if(h[1]<=0n||nil(h)&&f.zero(v.h[0]))continue;
  if(rows.some(q=>over(q.x,x)&&over(q.h,h)&&f.zero(R.sub(q.v.x,v.x)[0])&&f.zero(R.sub(q.v.h,v.h)[0])))continue;
  const e=[...new Set(V.extra[i].map(j=>col[j]).filter(j=>!old.has(j)))];rows.push({v,x,h,e,i});
 }
 const pal=P.paletteTable(rows.map(p=>p.e),3).filter(p=>p.ids.length>=7);
 if(!pal.length)return {palettes:0,hits:[],signed:0};
 const wanted=new Set(pal.flatMap(z=>z.ids)),sites=[];for(const j of wanted){const q=rows[j],y=radical(q.h);if(y)for(const Y of [y,neg(y)])sites.push({q,j,xy:[q.x,Y]});}
 const Ds=L.slice(),edges=sites.map(()=>[]);for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){edges[i][j]=Ds.length;Ds.push(dist(sites[i].xy,sites[j].xy));}
 const dc=tags(Ds),seed=new Set(dc.slice(0,5)),index=new Map(col.map((c,i)=>[c,dc[i]])),spokes=sites.map(t=>V.extra[t.q.i].map(i=>dc[i])),hits=[];
 for(const p of pal){const ids=new Set(p.ids),pool=sites.map((q,i)=>ids.has(q.j)?i:-1).filter(i=>i>=0),start=new Set([...seed,...p.L.map(k=>index.get(k))]);let ok=false;
  function visit(sel,vs,k){if(sel.length>=13){ok=true;return;}
   for(let j=0;!ok&&j<vs.length&&sel.length+vs.length-j>=13;j++){const i=vs[j],n=new Set([...k,...spokes[i],...sel.map(l=>dc[edges[i][l]])]);if(n.size>8)continue;
    const tail=vs.slice(j+1).filter(w=>new Set([...n,...spokes[w],...sel.map(l=>dc[edges[w][l]]),dc[edges[w][i]]]).size<=8);visit([...sel,i],tail,n);}
  }
  visit([],pool,start);if(ok)hits.push({p:p.L,rows:p.ids.map(i=>rows[i].i)});
 }
 return {palettes:pal.length,hits,signed:sites.length};
}
function batch(roots,lo,hi){const B=P.bank(),V=P.forms(B),hits=[];let palettes=0,maximum=0;
 for(let j=lo;j<Math.min(hi,roots.length);j++){const q=grade(B,V,roots[j]);palettes+=q.palettes;maximum=Math.max(maximum,q.signed);if(q.hits.length)hits.push({j,hits:q.hits});}
 return {lo,hi:Math.min(hi,roots.length),palettes,maximum,hits};}
module.exports={supports,tags,grade,batch};
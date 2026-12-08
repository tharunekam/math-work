'use strict';
const Z=require('../symmetric-ruler/high-symbolic.js'),{real,rootUnion}=require('../symmetric-ruler/low-projection.js');
const {primitiveZ,gcdZ,divZ}=require('../six-higher-model-nine-projection.js');
const {c,T,one,add,sub,mul,sq,scale}=Z,d=sub(one,T),h=sq(d),t2=sq(T);
const pins=[Z.neg(d),[],d,T],old=[h,scale(h,4),one,t2,sq(sub(d,T))];
const key=a=>a.map(q=>q.join()).join('|'),aff=(p=[],u=[])=>[p,u],plus=(a,b)=>a.map((p,i)=>add(p,b[i])),minus=(a,b)=>a.map((p,i)=>sub(p,b[i])),times=(a,k)=>a.map(p=>mul(p,k));
const excluded=[[0n,1n],[-1n,1n],[-1n,2n],[-1n,3n],[-2n,3n],[-3n,4n]];
function roots(p){if(p.length<2)return [];p=primitiveZ(p);for(const f of excluded)while(p.length>1){const q=divZ(p,f);if(!q)break;p=q;}return real(p);}
function charts(){const list=[],catalog=new Map();
 function make(name,norm,twoX){const spokes=pins.map(p=>plus(minus(norm,times(twoX,p)),aff(sq(p)))),K=[...new Map([...old.map(p=>aff(p)),...spokes].map(v=>[key(v),v])).values()];if(K.length!==8)throw Error('seed size '+name);const tag=K.map(key).sort().join(';');if(!catalog.has(tag)){catalog.set(tag,true);list.push({name,K});}}
 // The chart coordinate is twice the abscissa or the squared norm, respectively.
 for(let i=0;i<4;i++)for(let j=0;j<5;j++)make('old-'+i+'-'+j,aff(sub(old[j],sq(pins[i])),pins[i]),aff([],one));
 for(let i=0;i<4;i++)for(let j=0;j<i;j++)make('bisect-'+j+'-'+i,aff([],one),aff(add(pins[i],pins[j])));
 return list;
}
function raw(z){const K=z.K,rows=[],polys=[],ids=new Map();
 function id(p){const k=p.join();if(!ids.has(k)){ids.set(k,polys.length);polys.push(p);}return ids.get(k);}
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++)for(let e=0;e<8;e++){
  const g=minus(plus(K[a],K[c]),plus(times(K[b],[2n]),aff(scale(h,2))));
  const l=plus(times(minus(minus(K[e],K[b]),aff(t2)),d),times(minus(minus(K[a],K[b]),aff(h)),T));
  const det=sub(mul(g[0],l[1]),mul(g[1],l[0]));
  rows.push({w:[a,b,c,e],g:g.map(id),l:l.map(id),det:id(det)});
 }
 return {K,rows,polys};
}
const normalize=(n,d)=>{const g=gcdZ(n,d);if(g.length>1){n=divZ(n,g);d=divZ(d,g);}let z=[...n,...d].reduce(require('../six-higher-model-nine-projection.js').gbig,0n);if(d.at(-1)<0n)z=-z;return [n.map(v=>v/z),d.map(v=>v/z)];};
function generic(B){
 const known=new Map(),free=[],used=new Map();
 for(const r of B.rows){const g=r.g.map(i=>B.polys[i]),l=r.l.map(i=>B.polys[i]);if(B.polys[r.det].length)continue;
  const u=g[1].length?g:l;if(!u[1].length){if(!g[0].length&&!l[0].length)free.push(r.w);continue;}
  const q=normalize(Z.neg(u[0]),u[1]),k=key(q);if(!used.has(k)){const [m,d]=q,E=B.K.map(v=>add(mul(v[0],d),mul(v[1],m)));used.set(k,E.every(p=>p.length)&&new Set(E.map(v=>v.join())).size===8);}
  if(used.get(k)){if(!known.has(k))known.set(k,{q,w:[]});known.get(k).w.push(r.w);}
 }
 return {points:[...known.values()],free};
}
function projection(i){const z=charts()[i],B=raw(z),G=generic(B),critical=new Map();
 function keep(p){if(p.length>1){const q=primitiveZ(p);critical.set(q.join(),q);}}
 for(const p of B.polys)keep(p);
 for(let a=0;a<G.points.length;a++)for(let b=0;b<a;b++){const [m,d]=G.points[a].q,[n,e]=G.points[b].q;keep(sub(mul(m,e),mul(n,d)));}
 const max=G.points.reduce((k,s)=>Math.max(k,s.w.length+G.free.length),G.free.length);
 const cells=rootUnion();for(const p of critical.values())for(const r of roots(p))cells.include(r);
 return {i,name:z.name,equations:B.rows.length,free:G.free.length,points:G.points.length,maximumWords:max,polynomials:critical.size,roots:cells.values()};
}
module.exports={T,d,h,t2,pins,old,key,aff,roots,charts,raw,normalize,generic,projection};
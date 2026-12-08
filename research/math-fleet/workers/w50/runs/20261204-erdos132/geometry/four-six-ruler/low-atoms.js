'use strict';
const B=require('./observer-bank.js'),D=require('./double-seed-projection.js'),{pg,modp}=require('../six-higher-eight-pin-curve-sieve.js');
const {primitiveZ,divZ,gcdZ}=B.P,trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;};
function lowAtoms(){
 const S=D.setup(),{z,diff,forbidden}=S,parts=[],cache=new Map(),masks=[];
 const mod=p=>trim(p.map(a=>modp(Number(a%65521n))));
 // A Kronecker gcd at the collision-free substitution is a sufficient coprimality filter.
 function gcd(a,b){if(a.length===1||b.length===1)return [1n];const ka=a.join(),kb=b.join(),key=ka<kb?ka+'|'+kb:kb+'|'+ka;if(cache.has(key))return cache.get(key);
  const x=mod(a),y=mod(b);if((x.length===a.length||y.length===b.length)&&pg(x,y).length===1)return [1n];
  const g=D.gcd(a,b);cache.set(key,g);return g;}
 function peel(p,b){while(p.length>1){const g=gcd(p,b);if(g.length<=1)break;p=divZ(p,g);if(!p)throw Error('bad peel');}return p;}
 for(const [i,row]of z.rows.entries()){const [a,b]=row.e,Q=[diff(a,b),...Array.from({length:6},(_,j)=>[diff(a,j),diff(b,j)]).flat()],ids=[];
  for(let p of Q){if(!p.length)throw Error('generic one-fresh row');for(const f of [...forbidden,row.H])p=peel(p,f);if(p.length<=1)continue;
   const U=B.decode(p),dx=D.pack(U.map(q=>q.slice(1).map((a,i)=>a*BigInt(i+1)))),dy=D.pack(U.slice(1).map((q,i)=>q.map(a=>a*BigInt(i+1))));
   const g=D.gcd(p,D.gcd(dx,dy));if(g.length>1)p=divZ(p,g);p=primitiveZ(p);ids.push(p);}
  masks.push(ids);
  for(let p of ids)for(let j=0,n=parts.length;j<=n&&p.length>1;j++){
   if(j===n){parts.push({p,ids:new Set([i])});break;}const a=parts[j],g=gcd(p,a.p);if(g.length<=1)continue;const h=divZ(a.p,g);
   if(h.length<=1)a.ids.add(i);else{a.p=primitiveZ(h);parts.push({p:g,ids:new Set([...a.ids,i])});}p=divZ(p,g);
  }
 }
 return {z,parts,masks};
}
function receipt(){const v=lowAtoms();return {atoms:v.parts.map(p=>({p:B.decode(p.p).map(q=>q.map(String)),ids:[...p.ids].sort((a,b)=>a-b)})),input:v.masks.reduce((n,g)=>n+g.length,0)};}
module.exports={lowAtoms,receipt};
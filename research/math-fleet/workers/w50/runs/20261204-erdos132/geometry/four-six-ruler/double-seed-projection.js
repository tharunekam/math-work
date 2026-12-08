'use strict';
const B=require('./observer-bank.js'),{group}=require('./pin-symmetry.js'),{gcdV}=require('../six-higher-model-one-reflected-spokes.js'),{allResZ}=require('../six-higher-model-one-step-projection.js');
const {primitiveMat,primitiveZ,gcdZ,divZ,prodZ,diffZ}=B.P,unit=[1n],pack=rows=>{const p=[];for(let j=0;j<rows.length;j++)for(let i=0;i<rows[j].length;i++){const n=B.block*j+i;while(p.length<=n)p.push(0n);p[n]=rows[j][i];}return B.P.nztrim(p);};
function gcd(a,b){if(!a.length)return primitiveZ(b);if(!b.length)return primitiveZ(a);if(a.length===1||b.length===1)return unit;
 const P=primitiveMat(B.decode(a)),Q=primitiveMat(B.decode(b)),c=gcdZ(P.content,Q.content),h=gcdV(P.rows,Q.rows);return primitiveZ(prodZ(c,pack(h)));}
function strip(a,b){if(!b.length)return unit;while(a.length>1){const g=gcd(a,b);if(g.length<=1)break;a=divZ(a,g);if(!a)throw Error('bivariate saturation');}return a;}
function swap(p){const z=B.decode(p),q=[];for(let j=0;j<z.length;j++)for(let i=0;i<z[j].length;i++)if(z[j][i]){while(q.length<=i)q.push([]);while(q[i].length<=j)q[i].push(0n);q[i][j]=z[j][i];}return pack(q);}
function setup(){
 const z=B.bank(),action=group(z),seen=new Set(),pairs=[];
 for(let i=0;i<z.rows.length;i++)for(let j=0;j<i;j++)if(!seen.has(i+','+j)){
  for(const p of action.action){const a=p[i],b=p[j];seen.add(Math.max(a,b)+','+Math.min(a,b));}pairs.push([j,i]);}
 const cache=new Map(),nf=new Map();function norm(a){const f=primitiveZ(a),k=f.join();if(!nf.has(k))nf.set(k,f);return nf.get(k);}
 function diff(a,b){const x=Math.min(a,b),y=Math.max(a,b),k=x*1024+y;if(!cache.has(k))cache.set(k,norm(B.cross(z.forms[x],z.forms[y])));return cache.get(k);}
 const forbidden=[];for(let i=0;i<6;i++){for(let j=0;j<i;j++)forbidden.push(diff(i,j));forbidden.push(z.O[i].n);}
 return {z,pairs,diff,forbidden};
}
function section(S,i,j,orientation){
 const {z,diff,forbidden}=S,a=z.rows[i],b=z.rows[j],s=a.e,t=orientation?b.e.slice().reverse():b.e;
 let f=diff(s[0],t[0]),g=diff(s[1],t[1]);if(!f.length&&!g.length)throw Error('two distinct generic seeds have the same fresh pair');
 const exc=[...forbidden,a.H,b.H,diff(s[0],s[1]),...s.flatMap(k=>[0,1,2,3,4,5].map(l=>diff(k,l)))];
 const xa=B.cross(a.spokes[0],b.spokes[0]),xb=B.cross(a.spokes[1],b.spokes[1]),same=gcd(xa,xb);
 if(!same.length)throw Error('unsigned site identity');if(same.length>1)exc.push(same);
 for(const e of exc){if(f.length)f=strip(f,e);if(g.length)g=strip(g,e);if(f.length===1||g.length===1)return {curves:[],u:[],v:[]};}
 const c=gcd(f,g),curves=c.length>1?[c]:[];
 if(!f.length||!g.length)return {curves,u:[],v:[]};if(c.length>1){f=divZ(f,c);g=divZ(g,c);}
 if(f.length<=1||g.length<=1)return {curves,u:[],v:[]};
 function res(a,b){const p=primitiveZ(allResZ(B.decode(a),B.decode(b)));if(!p.length)throw Error('unresolved curve');return p.length===1?[]:divZ(p,gcdZ(p,p.slice(1).map((v,i)=>v*BigInt(i+1))));}
 const u=res(f,g),v=res(swap(f),swap(g));return {curves,u,v};
}
function batch(start,count){const S=setup(),rows=[],end=Math.min(S.pairs.length,start+count);for(let k=start;k<end;k++)for(let h=0;h<2;h++){
 const [i,j]=S.pairs[k],s=section(S,i,j,h);if(s.curves.length||s.u.length&&s.v.length)rows.push({k,i,j,h,c:s.curves.map(v=>B.decode(v).map(q=>q.map(String))),u:s.u.map(String),v:s.v.map(String)});}
 return {pairs:S.pairs.length,start,end,rows};}
module.exports={pack,gcd,strip,swap,setup,section,batch};
'use strict';
const B=require('./observer-bank.js'),D=require('./double-seed-projection.js'),{allResZ}=require('../six-higher-model-one-step-projection.js');
const {primitiveZ,gcdZ,divZ}=B.P,{add,mul,sub}=B.Z,unit=[1n],pow=(p,n)=>{let z=unit;for(let i=0;i<n;i++)z=mul(z,p);return z;};
function permute(curve,g){
 const p=B.pins,den=sub(p[g[1]],p[g[0]]),u=sub(p[g[2]],p[g[0]]),v=sub(p[g[3]],p[g[0]]);
 const deg=curve.reduce((n,q,j)=>Math.max(n,q.length?q.length-1+j:0),0);let z=[];
 for(let j=0;j<curve.length;j++)for(let i=0;i<curve[j].length;i++){const a=curve[j][i];if(a)z=add(z,B.Z.scale(mul(mul(pow(u,i),pow(v,j)),pow(den,deg-i-j)),a));}
 if(den.length>1)for(;;){const f=D.gcd(z,den);if(f.length<=1)break;z=divZ(z,f);}
 return primitiveZ(z);
}
function setup(data){
 const curves=data.atoms.map(a=>a.p.map(v=>v.map(BigInt))),p=curves.map(v=>primitiveZ(D.pack(v))),ids=new Map(p.map((v,i)=>[v.join(),i]));const action=[];
 function perm(g,rest){if(!rest.length){const move=curves.map(q=>ids.get(permute(q,g).join()));if(move.some(k=>k===undefined)||new Set(move).size!==p.length)throw Error('atom action incomplete');action.push(move);return;}for(const j of rest)perm([...g,j],rest.filter(k=>k!==j));}
 perm([],[0,1,2,3]);const pairs=[],seen=new Set();for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)if(!seen.has(i*p.length+j)){
  for(const m of action){const a=m[i],b=m[j];seen.add(Math.max(a,b)*p.length+Math.min(a,b));}pairs.push([j,i]);}
 return {curves,p,pairs};
}
function res(a,b){let v=primitiveZ(allResZ(a,b));if(!v.length)throw Error('two distinct supports share a curve');if(v.length===1)return [];return divZ(v,gcdZ(v,v.slice(1).map((a,i)=>a*BigInt(i+1))));}
function batch(G,start,count){const rows=[],end=Math.min(start+count,G.pairs.length);
 for(let k=start;k<end;k++){const [a,b]=G.pairs[k],u=res(G.curves[a],G.curves[b]);if(!u.length)continue;const v=res(B.decode(D.swap(G.p[a])),B.decode(D.swap(G.p[b])));if(v.length)rows.push({k,a,b,u:u.map(String),v:v.map(String)});}
 return {pairs:G.pairs.length,start,end,rows};
}
module.exports={permute,setup,res,batch};
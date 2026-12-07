'use strict';
const {torusDistances}=require('./torus-and-antidiagonal-distances.cjs');
const old=require('./torus-and-antidiagonal-direct-checks.json');
function direct(n,cap){
 const mod=x=>(x%n+n)%n,pack=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 const I=pack(1,0,0,1),dist=new Map([[I,0]]);let front=[I];
 for(let r=1;r<=cap&&front.length;r++){const next=[];for(let k of front){let d=k%n;k=(k-d)/n;let c=k%n;k=(k-c)/n;let b=k%n,a=(k-b)/n;
  const ns=[pack(b,mod(-a),d,mod(-c)),pack(mod(-b),a,mod(-d),c),pack(a,mod(b+a),c,mod(d+c)),pack(a,mod(b-a),c,mod(d-c))];
  for(const w of ns)if(!dist.has(w)){dist.set(w,r);next.push(w);}
 }front=next;}
 const get=A=>{const h=Math.min(dist.get(pack(...A.map(mod)))??Infinity,dist.get(pack(...A.map(x=>mod(-x))))??Infinity);return Number.isFinite(h)?h:null;};
 const rows=[];for(let u=1;2*u<=n;u++){let v=1;while(v<n&&u*v%n!==1)v++;if(v===n)continue;
  rows.push([u,get([u,0,0,v]),get([0,-v,u,0])]);}return rows;
}
function verify(){const out=[];for(const a of old){const b=torusDistances(a.n,a.cap),c=direct(a.n,a.cap);
 if(JSON.stringify(a)!==JSON.stringify(b)||JSON.stringify(a.rows)!==JSON.stringify(c))throw Error('distance disagreement '+a.n);
 out.push({n:a.n,unitClasses:a.rows.length,cap:a.cap});}return out;}
if(require.main===module)console.log(JSON.stringify(verify()));module.exports={verify};

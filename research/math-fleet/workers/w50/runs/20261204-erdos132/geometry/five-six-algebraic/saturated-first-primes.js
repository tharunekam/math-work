'use strict';
const {primeAlgebra}=require('./prime-polynomial.js');
const {records,scan}=require('./residue-scan.js');

function binomial(n,k){let v=1n;for(let i=1;i<=k;i++)v=v*BigInt(n+1-i)/BigInt(i);return v;}
function primitive(p){while(p.length&&!p.at(-1))p.pop();let g=0n;for(let a of p){if(a<0n)a=-a;let b=g;while(b){[a,b]=[b,a%b];}g=a;}return g>1n?p.map(x=>x/g):p;}
function lift(h){
  const d=h.length-1,p=Array(2*d+1).fill(0n);
  for(let n=0;n<=d;n++)for(let j=0;j<=n;j++)p[d-n+2*j]+=BigInt(h[n])*binomial(n,j);
  return primitive(p);
}
function vanishes(U,sum){
  if(!sum.size)return true;
  const keys=[...sum.keys()],lo=Math.min(...keys),hi=Math.max(...keys);
  let a=primitive(Array.from({length:hi-lo+1},(_,j)=>sum.get(j+lo)||0n));
  while(a.length>=U.length){
    const d=a.length-U.length,b=a.at(-1),t=U.at(-1);
    a=a.map(x=>x*t);for(let j=0;j<U.length;j++)a[d+j]-=b*U[j];
    a=primitive(a);
  }
  return a.length===0;
}
function relation(U,n,s){if(n===0)return s===1;return vanishes(U,new Map([[n,1n],[0,-BigInt(s)]]));}
function rootsFor(model,U,B){
  const characters=B.H.slice(),candidates=[];
  for(let i=0;i<B.H.length;i++)for(let j=0;j<i;j++)for(const e of [-1,1])characters.push(B.H[i].map((x,k)=>x+e*B.H[j][k]));
  for(let k=-4;k<=4;k++)for(const s of [1,-1]){
    if(!characters.some(([a,b])=>relation(U,a+k*b,s===-1&&Math.abs(b)%2?-1:1)))continue;
    if(!candidates.some(([l,r])=>relation(U,k-l,r*s)))candidates.push([k,s]);
  }
  return candidates;
}
function multiplicity(poly,U,k,s){
  const max=Math.max(...poly.map(z=>z[1]));
  for(let e=0;e<=max;e++){
    const shell=new Map();
    for(const [i,j,c] of poly)if(j>=e){
      const t=i+k*(j-e),v=BigInt(c)*binomial(j,e)*(s===-1&&(j-e)%2?-1n:1n);
      shell.set(t,(shell.get(t)||0n)+v);
    }
    if(!vanishes(U,shell))return e;
  }
  return null;
}
function fixedFactors(w,table){
  const B=records(w.model),U=lift(w.h),bad=rootsFor(w.model,U,B),pool=w.retainedFactorIds??table.factors.map((_,i)=>i);
  return {bad,rows:pool.map(id=>{const r=table.factors[id],ms=bad.map(([k,s])=>multiplicity(r.poly,U,k,s));
    return {id,ms:ms.includes(null)?null:ms};})};
}
function specialize(w,table,prep,p,u,group){
  if(!Number.isSafeInteger(p)||p<3||p%2===0)throw Error('odd prime required');
  for(let d=3;d*d<=p;d+=2)if(p%d===0)throw Error('composite modulus');
  if(!Number.isSafeInteger(u)||u<=0||u>=p)throw Error('nonzero residue required');
  const K=primeAlgebra(p),B=records(w.model),cut=[10,6][w.model],red=x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p));
  if(w.h.reduceRight((x,c)=>(x*K.red(u+K.inv(u))+red(c))%p,0)!==0)throw Error('unmatched first trace');
  const modpow=(x,n)=>{let y=1;for(let j=0;j<Math.abs(n);j++)y=y*x%p;return n<0?K.inv(y):y;};
  const rows=[];
  for(const z of prep.rows){const f=table.factors[z.id],ids=group?f.ids.filter(t=>group.has(t)):f.ids;if(!ids.length)continue;
    if(z.ms===null){rows.push({ids,poly:[[0,0,'0']]});continue;}
    let degree=Math.max(...f.poly.map(t=>t[1])),v=Array(degree+1).fill(0);
    for(const [a,b,c] of f.poly)v[b]=K.red(v[b]+modpow(u,a)*red(c));
    for(let i=0;i<prep.bad.length;i++){const [k,s,b=1]=prep.bad[i],root=K.red(s*modpow(u,k));
      for(let h=0;h<z.ms[i];h++){const q=Array(degree-b+1).fill(0);for(let j=degree;j>=b;j--)q[j-b]=K.red(v[j]+root*(q[j]||0));
        for(let j=0;j<b;j++)if(K.red((v[j]||0)+root*(q[j]||0)))throw Error('inexact monic division');
        v=q;degree-=b;
      }
    }
    rows.push({ids,poly:v.map((c,j)=>[0,j,String(c)])});
  }
  if(new Set(rows.flatMap(r=>r.ids)).size<cut)return {u,possible:false,byIds:true};
  return scan(w.model,{factors:rows},p,u,B);
}
function prove(w,table,flags=w.fields){
  const factors=fixedFactors(w,table),groups=w.retainedRecordGroups?w.retainedRecordGroups.map(s=>new Set(s)):[null];
  const grades=[];for(const f of flags){
    const g=groups.map(s=>specialize(w,table,factors,f.p,f.u,s));grades.push({p:f.p,u:f.u,groups:g});
    if(g.every(s=>!s.possible))return {h:w.h,factors,grades,closed:true};
  }
  return {h:w.h,factors,grades,closed:false};
}
module.exports={lift,vanishes,rootsFor,multiplicity,fixedFactors,specialize,prove};
if(require.main===module){
  const fs=require('node:fs'),input=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  const w=input.qualifier||input;
  const result=prove(w,require('./factors-'+w.model+'.json'),input.flags||w.fields);
  console.log(JSON.stringify(result));
}

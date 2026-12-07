"use strict";
function need(x,s){if(!x)throw Error(s);}
const mod=(x,q)=>(x%q+q)%q;
function field(q){
  const val=v=>mod(v[0],q)+q*mod(v[1],q)+q*q*mod(v[2],q);
  const dec=x=>[x%q,Math.floor(x/q)%q,Math.floor(x/(q*q))%q];
  function plus(x,y,sgn=1){const a=dec(x),b=dec(y);return val(a.map((r,i)=>r+sgn*b[i]));}
  return {q,val,dec,plus};
}
function b3(X,G){
  const vals=new Set();
  for(let i=0;i<X.length;i++)for(let j=i;j<X.length;j++)for(let k=j;k<X.length;k++){
    const s=G.plus(G.plus(X[i],X[j]),X[k]);
    if(vals.has(s))return false;vals.add(s);
  }
  return true;
}
function dot(a,b,q){return mod(a[0]*b[0]+a[1]*b[1]+a[2]*b[2],q);}
function recordChart(q,vectors){
  const G=field(q),X=vectors.map(v=>G.val(v));need(b3(X,G),"true modular chart");
  const gaps=new Map();
  for(const x of X)for(const y of X)if(x!==y){
    const d=G.plus(x,y,-1);need(!gaps.has(d),"directed uniqueness");gaps.set(d,[x,y]);
  }
  const lines=[[1,0,0],[1,1,1],[0,1,1]].map(v=>new Set(Array.from({length:q},(_,t)=>G.val(v.map(z=>z*t)))));
  let neighbours=0,onlyLine=0,headOrTail=0;
  for(const [d,[x,y]] of gaps)for(const [e,[a,b]] of gaps)if(d<e){
    const f=G.plus(d,e,-1),shared=x===a||y===b,along=lines.some(l=>l.has(f));
    if(gaps.has(f))need(shared,"secant pair must share head or tail");
    if(gaps.has(f)||along){neighbours++;if(!shared)onlyLine++;else headOrTail++;}
  }
  const n=X.length;let sum=0,max=0,orientations=0;
  for(let normal=1;normal<q**3;normal++){
    const u=G.dec(normal),bins=new Array(q).fill(0);
    for(const v of vectors)bins[dot(u,v,q)]++;
    const energy=bins.reduce((a,c)=>a+c*c,0);
    sum+=energy;max=Math.max(max,energy);orientations++;
  }
  need(sum===(q**3-1)*n+(q*q-1)*n*(n-1),"orientation average, exact");
  return {q,n,neighbours,onlyLine,headOrTail,orientations,orientationEnergy:sum,max};
}
function integerRoot3Floor(a,high){
  let lo=0n,hi=high+1n;
  while(hi-lo>1n){const m=(hi+lo)/2n;if(m**3n<=a)lo=m;else hi=m;}
  return lo;
}
function endpoint(q){
  const Q=BigInt(q);let prefix=0n,momentLower=0n,momentUpper=0n,scales=0;
  for(let i=1;i<=q;i++){
    const v=integerRoot3Floor(Q*Q/(BigInt(i)**2n),Q);
    const u=BigInt(Math.floor(Math.sqrt(Number(v))));
    need(u*u<=v&&(u+1n)**2n>v,"integer root");
    momentLower+=v*u;momentUpper+=v*(u+1n);prefix+=v;
    if((i&(i-1))===0){
      need(8n*prefix**3n>=Q*Q*BigInt(i),"sharp decreasing profile");
      scales++;
    }
  }
  return {q,scales,totalSites:String(prefix),momentLower:String(momentLower),momentUpper:String(momentUpper)};
}
function run(){
  const rows=[];
  for(const q of [5,7,11]){
    const n=Math.min(8,q),v=Array.from({length:n},(_,t)=>[t,mod(t*t,q),mod(t**3,q)]);
    rows.push(recordChart(q,v));
    rows.push(recordChart(q,v.map(([x,y,z])=>[mod(x+y,q),mod(y+z,q),z])));
  }
  const q=11,non=[[0,0,0],[6,1,1],[7,2,4],[2,3,9],[7,4,5],[7,5,3],[10,6,3]];
  rows.push(recordChart(q,non));need(rows.some(x=>x.onlyLine>0),"need line-only companion cases");
  return {rows,profiles:[64,512,4096,32768].map(endpoint)};
}
console.log(JSON.stringify(run(),null,2));

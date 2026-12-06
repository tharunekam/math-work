'use strict';

function assert(condition, tag) {
  if (!condition) throw Error(tag);
}
function parity(x) {
  let p = 0;
  while (x) { p ^= 1; x &= x-1; }
  return p;
}
function permutations(a) {
  return a.length === 0 ? [[]] : a.flatMap(x =>
    permutations(a.filter(y => y !== x)).map(p => [x,...p]));
}
function cube(n) {
  const N = 2**n, edges = [], num = new Map();
  for (let i=0;i<n;i++) for (let x=0;x<N;x++) if (!(x&(1<<i))) {
    num.set(i*N+x,edges.length); edges.push([i,x]);
  }
  const group = [];
  for (const perm of permutations(Array.from({length:n},(_,i)=>i))) {
    for (let t=0;t<N;t++) group.push(edges.map(([i,x]) => {
      let v=t;
      for (let j=0;j<n;j++) if (x&(1<<j)) v ^= 1<<perm[j];
      return num.get(perm[i]*N+(v&~(1<<perm[i])));
    }));
  }
  return {n,N,E:edges.length,G:group.length,group,edges,num};
}
function covariance(c,mask) {
  const {E,G,group}=c;
  const f=Array.from({length:E},(_,e)=>(mask>>e)&1), m=f.reduce((a,b)=>a+b,0);
  const C=Array.from({length:E},()=>Array(E).fill(0));
  for (const perm of group) {
    const b=perm.map(z=>E*f[z]-m);
    for(let i=0;i<E;i++) for(let j=0;j<E;j++) C[i][j]+=b[i]*b[j];
  }
  const den=G*m*(E-m);
  for(const row of C) {
    assert(row.reduce((a,b)=>a+b,0)===0,'constant eigenvalue');
    assert((c.n-1)*row.reduce((s,t)=>s+t*t,0)<=E*den*den,'row square bound');
  }
  return {C,den,m};
}
function spectrum(c,cov) {
  const {n,N,E,edges,num}=c, {C,den}=cov;
  let trace=0, blocks=0;
  for(let S=0;S<N;S++) {
    const axes=Array.from({length:n},(_,i)=>i).filter(i=>!(S&(1<<i)));
    if(!axes.length) continue;
    let d=null, o=null;
    for(const i of axes) for(const j of axes) {
      let b=0;
      for(let e=0;e<E;e++) if(edges[e][0]===j)
        b+=C[num.get(i*N)][e]*(parity(edges[e][1]&S)?-1:1);
      if(i===j) { if(d===null)d=b; else assert(d===b,'diagonal block'); }
      else { if(o===null)o=b; else assert(o===b,'off-diagonal block'); }
    }
    o=o??0;
    const eigen=[d+(axes.length-1)*o];
    if(axes.length>1)eigen.push(d-o);
    for(const e of eigen) assert(e>=0&&(n-1)*e<=E*den,'spectral interval');
    trace+=d*axes.length; blocks++;
  }
  assert(trace===E*den,'trace one');
  return blocks;
}
function variance(c,cov,mask,weights,rule) {
  const {n,E,G,group,edges}=c,{C,m}=cov;
  const w=edges.map(([i])=>weights[i]), Z=w.reduce((a,b)=>a+b,0);
  const bits=(e,x,y)=>(rule[e]>>(x+2*y))&1;
  const b=[],d=[],h=[];
  for(let i=0;i<E;i++){
    d[i]=bits(i,1,1)-bits(i,1,0)-bits(i,0,1)+bits(i,0,0);
    b[i]=E*(bits(i,1,0)-bits(i,0,0))+m*d[i];
    h[i]=E*(bits(i,0,1)-bits(i,0,0))+m*d[i];
  }
  let F=0n;
  for(let i=0;i<E;i++) for(let j=0;j<E;j++) {
    const k=C[i][j];
    F+=BigInt(w[i]*w[j])*BigInt((b[i]*b[j]+h[i]*h[j])*k*G+d[i]*d[j]*k*k);
  }
  let sum=0n, sq=0n;
  for(const g of group) for(const g2 of group) {
    let t=0;
    for(let i=0;i<E;i++) t+=w[i]*bits(i,(mask>>g[i])&1,(mask>>g2[i])&1);
    sum+=BigInt(t);sq+=BigInt(t*t);
  }
  const D=BigInt(G*G)*sq-sum*sum;
  assert(BigInt(G*G)*F===BigInt(E**4)*D,'exact two-copy variance');
  assert(BigInt(4*(n-1)*weights.reduce((a,b)=>a+b,0))*D <=
    BigInt(n*Math.max(...weights))*BigInt(G)**4n*BigInt(Z)**2n,'direction weight bound');
}
function run(n) {
  const c=cube(n),end=2**c.E-1;
  let blocks=0, cases=0;
  for(let mask=1;mask<end;mask++) {
    const cov=covariance(c,mask);
    blocks+=spectrum(c,cov);
    if(mask<=15 || mask===end-1 || mask===Math.floor(end/3) || mask===Math.floor(end*2/3)) {
      for(const w of [Array(n).fill(1),Array.from({length:n},(_,i)=>i+1),Array.from({length:n},(_,i)=>i===0?0:1)]) {
        for(let t=0;t<3;t++) {
          const r=c.edges.map(([a,x],e)=>(7*e+5*t+3*(x^mask)+a*t)&15);
          variance(c,cov,mask,w,r);
          cases++;
        }
      }
    }
  }
  return {n,isometries:c.G,nonconstantGraphs:end-1,characterBlocks:blocks,weightedTwoCopyCases:cases};
}

function hypergeometricControls(n) {
  const m=n/2;
  const choose=(a,b)=>{
    let value=1;
    for(let i=1;i<=b;i++) value=value*(a+1-i)/i;
    return value;
  };
  const den=choose(n,m);
  let sum=0,centered=0;
  for(let u=0;u<=m;u++) {
    const mass=choose(m,u)**2;
    sum+=mass;
    centered+=mass*(4*u-n)**2;
  }
  if(sum!==den || BigInt(centered)*BigInt(n-1)!==BigInt(den)*BigInt(n*n))
    throw Error('sharp hypergeometric variance');
  return {dimension:n,permutedDirectionSets:den};
}

console.log(JSON.stringify({dimensions:[run(2),run(3)],sharpUniform:[2,4,6,8,10,12,14,16].map(hypergeometricControls)},null,2));

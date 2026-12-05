'use strict';
const {q,zero,one,check,expLower,smallLevels,integralPrefix}=require('./verify.cjs');
const A=q(33827,100000), B=q(37686,100000), L=q(291644,100000);
const C=q(1152,10000),D=q(1307,10000),rate=x=>C.sub(D.mul(x));
const vlo=q(314159,300000),vhi=q(314160,300000),h=q(407,2000);
function surface() {
  const s=q(25,64),ratio=q(1600,1681);
  let term=one,sum=one;
  for(let j=1;j<=120;j++) {
    const factor=s.add(q(j-1)).div(q(j));
    term=term.mul(factor).mul(factor).mul(ratio);
    sum=sum.add(term);
  }
  const bound=sum.add(term.mul(ratio).div(one.sub(ratio)));
  check(bound.lt(q(140737,100000)));
  check(9n**25n*1000000n**32n < 41n**25n*305855n**32n);
  check(q(81).lt(expLower(q(439446,100000),28)));
  const upper=q(305855,1000000).mul(bound);
  check(h.lt(vlo.mul(q(3)).mul(one.sub(upper)).div(q(2).mul(q(439446,100000)))));
  const u=vlo.sub(q(1,16)),v=vhi.sub(q(1,16));
  check(A.lt(q(2).mul(h).mul(u).sub(q(1,16))));
  check(q(2).mul(h).mul(v).mul(v).div(vlo).lt(B));
  check(q(1024,3).lt(expLower(q(2).mul(L),30)));
  const a12=q(2).mul(h).mul(vlo.sub(q(1,12))).sub(q(1,12)),v12=vhi.sub(q(1,12));
  const b12=q(2).mul(h).mul(v12).mul(v12).div(vlo),l12=q(262875,100000),small=q(1,10000),k=q(1175,10000);
  check(q(576,3).lt(expLower(q(2).mul(l12),30)));
  check(q(2).mul(b12).mul(small).lt(a12));
  check(l12.mul(k).add(q(5).mul(b12).mul(small).mul(k).mul(k)).lt(a12.sub(b12.mul(small))));
}
function poly() {
  for(const m of [0,1]) {
    const term=x=>m?B.mul(q(2)).mul(x).sub(A):zero;
    const f=x=>A.sub(B.mul(x)).sub(L.add(term(x)).mul(rate(x))).sub(q(5).mul(B).mul(x).mul(rate(x)).mul(rate(x)));
    const df=x=>B.neg().sub(q(2*m).mul(B).mul(rate(x))).add(D.mul(L.add(term(x)))).sub(q(5).mul(B).mul(rate(x).mul(rate(x)).sub(q(2).mul(D).mul(x).mul(rate(x)))));
    for(let j=0;j<4;j++) {
      const l=q(j,8),r=q(j+1,8),step=q(1,24);
      for(const z of [f(l),f(l).add(step.mul(df(l))),f(r).sub(step.mul(df(r))),f(r)])check(zero.lt(z));
    }
  }
}
function rankBounds() {
  const grid=1000000000,phi=x=>x.mul(one.add(rate(x)));
  let u=grid/2,prod=one; const upper=[u],K=[rate(q(1,2))];
  for(let j=1;j<=27;j++) {
    const prev=q(u,grid);let l=0,r=u;
    while(r-l>1){const m=Math.floor((l+r)/2);if(phi(q(m,grid)).lt(prev))l=m;else r=m;}
    u=r;check(!phi(q(u,grid)).lt(prev));upper.push(u);
    prod=prod.mul(one.add(rate(q(u,grid))));K.push(prod.mul(K[0]));
  }
  check(one.lt(K[25].mul(q(606,233))));
  check(one.lt(K[27].mul(q(87835,39304))));
  const initial=[1,4,11,20,32,52,84,136,220,356,576];
  for(let j=0;j<initial.length;j++)check(q(initial[j]).lt(K[j+14].mul(q(2424))));
  const weights=upper.slice(1).map(k=>1115200n-(130700n*BigInt(k)+999999999n)/1000000000n);
  const prodW=t=>weights.slice(0,t).reduce((a,b)=>a*b,1n);
  check(997n*606n*prodW(25)>20000n*233n*1000000n**25n);
  check(997n*87835n*prodW(27)>20000n*39304n*1000000n**27n);
  return {upper,weights:weights.map(Number)};
}
function expUpper(x,k) {
  let t=one;for(let j=1;j<=k;j++)t=t.mul(x).div(q(j));
  return expLower(x,k).add(t.mul(x).div(q(k+1)).div(one.sub(x.div(q(k+2)))));
}
function modeConstant() {
  const e=expUpper(q(48121,100000),14);
  check(e.mul(e).lt(e.add(one)));
  check(expUpper(q(11108,100000),10).lt(q(11175,10000)));
  const c=q(53374,10000);
  check(c.add(q(3).sub(c.mul(q(48121,100000))).div(q(11108,100000))).lt(q(9223,1000)));
}
function validate() {
  surface();poly();modeConstant();const table=rankBounds();integralPrefix();
  let levels=0;
  smallLevels((n,g)=>{
    levels++;const total=g.reduce((x,y)=>x+y,0);let a=0,b=g[0];
    while(2*b<total)b+=g[++a];
    for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){
      if(j<=a&&j-i>=26)check(g[j]>g[i]);
      if(a<=i&&j-i>=31)check(g[i]>g[j]);
    }
  });
  return {levels,smallVolume:'47/400',early:26,late:31,window:56,...table};
}
if(require.main===module)console.log(JSON.stringify(validate()));

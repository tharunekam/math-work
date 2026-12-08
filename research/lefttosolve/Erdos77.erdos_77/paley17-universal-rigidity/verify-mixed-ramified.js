'use strict';
const assert=require('node:assert/strict');
const V=Array.from({length:17},(_,i)=>i),Q=new Set([1,2,4,8,9,13,15,16]);
const mod=(x,m)=>((x%m)+m)%m;
function power(x,n,m) {
  let y=1;for(;n;n=Math.floor(n/2),x=(x*x)%m)if(n%2)y=(y*x)%m;return y;
}
function ring(h,u) {
  const aa=17**Math.ceil(h/2),bb=17**Math.floor(h/2);
  const norm=(x,y)=>[mod(x,aa),mod(y,bb)];
  const plus=(x,y)=>norm(x[0]+y[0],x[1]+y[1]);
  const minus=(x,y)=>norm(x[0]-y[0],x[1]-y[1]);
  const mul=(x,y)=>norm(x[0]*y[0]+17*u*x[1]*y[1],x[0]*y[1]+x[1]*y[0]);
  const scalar=(x,z)=>norm(x[0]*z,x[1]*z);
  const inverse=x=>{
    const nu=mod(x[0]*x[0]-17*u*x[1]*x[1],aa);
    assert.ok(nu%17);
    const g=power(nu,aa-aa/17-1,aa);
    return norm(g*x[0],-g*x[1]);
  };
  function uniformizer(k) {
    return k%2?norm(0,(17*u)**Math.floor(k/2)):norm((17*u)**(k/2),0);
  }
  return {aa,bb,norm,plus,minus,mul,scalar,inverse,uniformizer,
    zero:x=>x[0]===0&&x[1]===0,unit:x=>x[0]%17!==0};
}
function widthEleven(R,M) {
  const A=M.map(r=>r.slice());
  for(let k=0;k<11;k++) {
    let i=k,j=k;
    while(i<17){j=k;while(j<17&&!R.unit(A[i][j]))j++;if(j<17)break;i++;}
    assert.ok(i<17);
    [A[k],A[i]]=[A[i],A[k]];
    for(const row of A)[row[k],row[j]]=[row[j],row[k]];
    const inv=R.inverse(A[k][k]);
    for(i=k+1;i<17;i++) {
      const c=R.mul(A[i][k],inv);
      for(j=k+1;j<17;j++) A[i][j]=R.minus(A[i][j],R.mul(c,A[k][j]));
    }
  }
  return A.slice(11).every(row=>row.slice(11).every(R.zero));
}
let state=0x170037;function rand(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state;}
const rows=[];
for(const u of [1,3])for(let h=1;h<=6;h++) {
  const R=ring(h,u),{aa,bb}=R;
  // Enumerate every scalar reducing to zero in the two-generator quotient.
  // Its normal form is a+b*pi with a mod 17^ceil(h/2), b mod 17^floor(h/2).
  let rootCount=0;const picked=[];
  if(h<=4) {
    for(let a=0;a<aa;a+=17)for(let b=0;b<bb;b++) {
      const z=[a,b];
      if(R.zero(R.plus(R.plus(R.mul(z,z),R.scalar(z,17)),R.norm(68,0)))) {
        rootCount++;if(picked.length<35)picked.push(z);
      }
    }
    const want=h<=2?17**Math.floor(h/2):u===1?34:0;
    assert.equal(rootCount,want);
  } else if(u===1) {
    for(const sign of [-1,1])for(let c=0;c<17;c++) {
      const z=R.plus(R.mul(R.norm(-17,sign),R.inverse(R.norm(2,0))),R.scalar(R.uniformizer(h-1),c));
      assert.ok(R.zero(R.plus(R.plus(R.mul(z,z),R.scalar(z,17)),R.norm(68,0))));
      picked.push(z);
    }
  }
  let passed=0,rejected=0;
  for(let test=0;test<55;test++) {
    const a=rand()%17, b=(a+1+rand()%16)%17,S=[a,b],outside=V.filter(i=>!S.includes(i));
    const j0=outside[rand()%outside.length];
    const z=picked.length?picked[rand()%picked.length]:R.norm(0,1+rand()%16);
    const pi=R.uniformizer(h<=2?Math.ceil(h/2):h-1);
    const transverse=Array.from({length:3},()=>R.scalar(pi,rand()%17));
    const dev=V.map(i=>{
      if(S.includes(i))return R.norm(1+rand()%16+17*(rand()%Math.ceil(aa/17)),rand()%bb);
      const invQ=power(mod((i-a)*(i-b),17),15,17);
      let v=z;for(let j=0;j<3;j++)v=R.plus(v,R.scalar(transverse[j],mod((i-j0)*i**j*invQ,17)));
      return v;
    });
    let expected=picked.length>0;
    if(h>=2 && test%4===0) {
      const i=outside.find(x=>x!==j0);
      dev[i]=R.plus(dev[i],R.uniformizer(h-1));expected=false;
    }
    const M=V.map(i=>V.map(j=>i===j?R.plus(R.norm(9,0),dev[i]):R.norm(Number(Q.has(mod(i-j,17))),0)));
    assert.equal(widthEleven(R,M),expected);
    expected?passed++:rejected++;
  }
  rows.push({piSquaredEquals17Times:u,precision:h,exhaustiveScalarRoots:h<=4?rootCount:null,
    actualGraphFits:passed,actualGraphRejections:rejected});
}
console.log(JSON.stringify({rings:'mixed characteristic, pi^2 = 17 or 3*17',
  actualGraphEliminations:rows.reduce((v,r)=>v+r.actualGraphFits+r.actualGraphRejections,0),rows},null,2));

'use strict';
const assert = require('node:assert/strict');
const V = Array.from({length:17},(_,i) => i);
const mod = x => ((x%17)+17)%17;
const powers = V.map(x => Array.from({length:17},(_,j) => {
  let v=1; for(let i=0;i<j;i++) v=mod(v*x); return v;
}));
const inv = V.map(x => V.find(y => mod(x*y)===1));
function rank(matrix) {
  const a=matrix.map(row => row.slice());
  let h=0;
  for(let j=0;j<a[0].length && h<a.length;j++) {
    let i=h; while(i<a.length && a[i][j]===0) i++;
    if(i===a.length) continue;
    [a[h],a[i]]=[a[i],a[h]];
    const u=inv[a[h][j]];
    for(i=h+1;i<a.length;i++) if(a[i][j]) {
      const q=mod(u*a[i][j]);
      for(let k=j;k<a[i].length;k++) a[i][k]=mod(a[i][k]-q*a[h][k]);
    }
    h++;
  }
  return h;
}
function product(a,b) {
  return a.map(row => b[0].map((_,j) => mod(row.reduce((v,x,i) => v+x*b[i][j],0))));
}
const Q = new Set([1,2,4,8,9,13,15,16]);
const B = V.map(i => V.map(j => Number(Q.has(mod(i-j)))+9*Number(i===j)));
for(const i of V) for(const j of V)
  assert.equal(B[i][j],mod(9*(1+powers[mod(i-j)][8])));
assert.equal(rank(B),9);

const transpose=a=>a[0].map((_,j)=>a.map(row=>row[j]));
function inverse(M) {
  const n=M.length;
  const a=M.map((r,i)=>r.concat(r.map((_,j)=>Number(i===j))));
  for(let j=0;j<n;j++) {
    let i=j;while(i<n&&!a[i][j])i++;assert.ok(i<n);
    [a[j],a[i]]=[a[i],a[j]];
    const u=inv[a[j][j]]; a[j]=a[j].map(x=>mod(x*u));
    for(i=0;i<n;i++) if(i!==j&&a[i][j]) {
      const v=a[i][j];a[i]=a[i].map((x,k)=>mod(x-v*a[j][k]));
    }
  }
  return a.map(row=>row.slice(n));
}
const beta=[1,8,28,56,70,56,28,8,1].map((c,j)=>mod(2*(j%2?-1:1)*inv[mod(c)]));
const exponents=[];
for(let k=0;k<=6;k++) {
  const entries=[],monomials=[];
  for(let a=0;a<6;a++)for(let b=a;b<6;b++)if(a+b===8-k)entries.push([a,b]);
  for(let p=0;p<4;p++)for(let q=p;q<4;q++)if(p+q===k)monomials.push([p,q]);
  const coefficient=(a,p,q)=>mod(beta[a+p]+(p===q?0:beta[a+q]));
  const matrix=entries.slice(1).map(([a,b])=>monomials.map(([p,q])=>
    mod(coefficient(a,p,q)-coefficient(entries[0][0],p,q))));
  const det=mod(matrix.length===1?matrix[0][0]:matrix[0][0]*matrix[1][1]-matrix[0][1]*matrix[1][0]);
  assert.equal(rank(matrix),monomials.length);
  exponents.push({k,entries,monomials,matrix,det});
}
assert.deepEqual(exponents.map(t=>t.det),[15,7,10,9,10,7,15]);
const constraints=exponents.flatMap(t=>t.entries.slice(1).map(pair=>[t.entries[0],pair]));
const supports=V.flatMap(i=>V.filter(j=>i<j).map(j=>[i,j]));
let tensorChecks=0;
for(const S of supports) for(const sample of [0,1,2]) {
  const Qs=V.map(x=>mod((x-S[0])*(x-S[1])));
  const I=S.concat(V.filter(i=>!S.includes(i)).slice(0,9));
  const unit=S.map((i,j)=>1+(i+3*j+7*sample)%16);
  const M=B.map((r,i)=>r.map((v,j)=>mod(v+(i===j && S.includes(i)?unit[S.indexOf(i)]:0))));
  const U=inverse(I.map(i=>I.map(j=>M[i][j])));
  const R=Array.from({length:4},(_,p)=>I.map(i=>Array.from({length:6},(_,a)=>
    Qs[i]?powers[i][p+a]:0)));
  for(let p=0;p<4;p++)for(let q=p;q<4;q++) {
    const a=product(product(transpose(R[p]),U),R[q]);
    const mat=a.map((row,i)=>row.map((v,j)=>mod(v+(p!==q?a[j][i]:0))));
    for(const [[i,j],[u,v]] of constraints) {
      let want=0;
      if(p+q+i+j===8)
        want=mod(beta[u+p]+(p!==q?beta[u+q]:0)-beta[i+p]-(p!==q?beta[i+q]:0));
      assert.equal(mod(mat[u][v]-mat[i][j]),want);
      tensorChecks++;
    }
  }
}
function mul(a,b) {
  const h=a.length,c=Array(h).fill(0);
  for(let i=0;i<h;i++)for(let j=0;j<h-i;j++) c[i+j]+=a[i]*b[j];
  return c.map(mod);
}
function unitInverse(a) {
  const b=Array(a.length).fill(0);b[0]=inv[a[0]];
  assert.ok(b[0]);
  for(let k=1;k<a.length;k++) {
    let s=0;for(let j=1;j<=k;j++)s+=a[j]*b[k-j];
    b[k]=mod(-s*b[0]);
  }
  return b;
}
function widthEleven(M,h) {
  const a=M.map(row=>row.map(e=>e.slice()));
  for(let k=0;k<11;k++) {
    let i=k,j=k;
    while(i<17) {
      j=k;while(j<17&&!a[i][j][0])j++;
      if(j<17)break;i++;
    }
    assert.ok(i<17);
    [a[k],a[i]]=[a[i],a[k]];
    for(let u=0;u<17;u++)[a[u][k],a[u][j]]=[a[u][j],a[u][k]];
    const iv=unitInverse(a[k][k]);
    for(i=k+1;i<17;i++) {
      const f=mul(a[i][k],iv);
      for(j=k+1;j<17;j++) {
        const correction=mul(f,a[k][j]);
        a[i][j]=a[i][j].map((v,l)=>mod(v-correction[l]));
      }
    }
  }
  for(let i=11;i<17;i++)for(let j=11;j<17;j++)
    if(a[i][j].some(x=>x!==0))return false;
  return true;
}
let state=0x170303;
function rand(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state%17;}
const jetChecks=[];
for(let h=1;h<=7;h++) {
  let yes=0,no=0;
  for(let trial=0;trial<48;trial++) {
    const S=supports[(trial*31+h)%supports.length];
    const Qs=V.map(x=>mod((x-S[0])*(x-S[1])));
    const deviations=V.map(i=>Array.from({length:h},(_,j)=>S.includes(i)?(j?rand():1+rand()%16):0));
    const cutoff=Math.ceil(h/2);
    for(let j=cutoff;j<h;j++) {
      const P=[rand(),rand(),rand(),rand()];
      for(const i of V) if(Qs[i]) deviations[i][j]=mod(inv[Qs[i]]*P.reduce((v,c,p)=>v+c*powers[i][p],0));
    }
    let expected=true;
    if(trial%3===1 && h>=3) {
      const v=cutoff-1,p=trial%4;
      for(const i of V)if(Qs[i])deviations[i][v]=mod(inv[Qs[i]]*powers[i][p]);
      expected=false;
    }
    if(trial%3===2 && h>=2) {
      const i=V.find(i=>Qs[i]);deviations[i][h-1]=mod(deviations[i][h-1]+1);expected=false;
    }
    const M=B.map((r,i)=>r.map((v,j)=>Array.from({length:h},(_,l)=>mod((l?0:v)+(i===j?deviations[i][l]:0)))));
    assert.equal(widthEleven(M,h),expected);
    expected?yes++:no++;
  }
  jetChecks.push({precision:h,passed:yes,detectedObstruction:no,
    liftsPerRankElevenResidue:(17n**BigInt(2*(h-1)+4*Math.floor(h/2))).toString()});
}
console.log(JSON.stringify({prime:17,antiDiagonalDualCoefficients:beta,
  quadraticBlocks:exponents,determinant:exponents.reduce((x,t)=>mod(x*t.det),1),
  actualPaleyPivotSupports:supports.length,unitSamplesPerSupport:3,
  actualSchurTensorComparisons:tensorChecks,truncatedPolynomialRingChecks:jetChecks},null,2));

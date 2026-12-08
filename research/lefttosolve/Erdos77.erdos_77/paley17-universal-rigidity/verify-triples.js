'use strict';

function arithmeticRows(window) {
 const vertices=Array.from({length:17},(_,i)=>i), rest=vertices.filter(i=>!window.includes(i)), residues=new Set([1,2,4,8,9,13,15,16]),power=[1,3,9,27,54,108,216], sz=m=>m.toString(2).replaceAll('0','').length;
 function determinant(a){let previous=1,sign=1;for(let k=0;k<a.length-1;k++){let j=k;while(j<a.length&&!a[j][k])j++;if(j===a.length)return 0;if(j!==k){[a[k],a[j]]=[a[j],a[k]];sign=-sign;}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let l=k+1;l<a.length;l++){let z=pivot*a[i][l],w=a[i][k]*a[k][l];if(!Number.isSafeInteger(z)||!Number.isSafeInteger(w)||!Number.isSafeInteger(z-w))throw Error('unsafe integer product');let v=(z-w)/previous;if(!Number.isSafeInteger(v))throw Error('inexact small Bareiss quotient');a[i][l]=v;}previous=pivot;}return sign*a.at(-1).at(-1);}
 const shifts=Array.from({length:128},(_,m)=>power.reduce((a,x,i)=>a+x*((m>>i)&1),0)),raw=[];
 for(let mask=0;mask<512;mask++)if(sz(mask)===5){const I=rest.filter((_,i)=>(mask>>i)&1),J=rest.filter((_,i)=>!((mask>>i)&1));
    raw.push(shifts.map((_,m)=>{let W=window.filter((_,i)=>!((m>>i)&1)),r=W.concat(I),c=W.concat(J);return determinant(r.map(i=>c.map(j=>Number(residues.has((j-i+17)%17)))));}));}
 return shifts.slice(0,8).flatMap(shift=>raw.map(r=>{let a=new Int16Array(432);r.forEach((v,i)=>a[shift+shifts[i]]=v);return a;}));
}
function modularMinor(rows,p,seed){
 const n=rows.length,m=rows[0].length,mod=x=>(x%p+p)%p;let z=seed>>>0;function next(){return z=(Math.imul(1664525,z)+1013904223)>>>0;}
 function perm(k){let a=Array.from({length:k},(_,i)=>i);if(seed)for(let i=k-1;i>0;i--){let j=next()%(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
 let R=perm(n),C=perm(m),base=[],ri=[],ci=[];const inv=Array.from({length:p},(_,i)=>i?Array.from({length:p},(_,k)=>k).find(k=>i*k%p===1):0);for(const i of R){let a=Int16Array.from(C,j=>mod(rows[i][j]));for(let k=0;k<m;k++){let v=a[k];if(!v)continue;if(base[k]){let old=base[k];for(let j=k;j<m;j++)a[j]=mod(a[j]-v*old[j]);}else{let u=inv[v];for(let j=k;j<m;j++)a[j]=a[j]*u%p;base[k]=a;ci.push(C[k]);ri.push(i);break;}}if(ri.length===326)break;}return {prime:p,seed,ri,ci};}
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
function bezout(a, b) {
  let x = 1n, y = 0n, u = 0n, v = 1n;
  while (b !== 0n) {
    const q = a / b;
    [a, b, x, u, y, v] = [b, a % b, u, x-q*u, v, y-q*v];
  }
  return a < 0n ? [-a, -x, -y] : [a, x, y];
}
const target = Array(432).fill(0n), f = [-4n, -1n, 1n];
for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++)
  target[i+3*j+9*k] = f[i]*f[j]*f[k];
function solve(rows, minor) {
  const [I,J]=[minor.ri,minor.ci], n=I.length;
  const a=J.map(j=>I.map(i=>BigInt(rows[i][j])).concat(target[j]));
  let prev=1n, sign=1n;
  for(let k=0;k<n-1;k++){
    let r=k;while(r<n && a[r][k]===0n) r++;
    assert.ok(r<n);
    if(r!==k){[a[k],a[r]]=[a[r],a[k]];sign=-sign;}
    const pivot=a[k][k];
    for(let i=k+1;i<n;i++){
      const ik=a[i][k], v=a[i], p=a[k];
      for(let j=k+1;j<=n;j++) v[j]=(pivot*v[j]-ik*p[j])/prev;
    }
    prev=pivot;
  }
  const det=sign*a[n-1][n-1];
  if(minor.determinant)assert.equal(det,BigInt(minor.determinant));
  const coefs=Array(n).fill(0n);
  for(let i=n-1;i>=0;i--){
    let value=det*a[i][n];
    for(let j=i+1;j<n;j++)value-=a[i][j]*coefs[j];
    assert.equal(value%a[i][i],0n); coefs[i]=value/a[i][i];
  }
  let div=coefs.reduce((g,c)=>bezout(g,c)[0],det);
  if(det<0n)div=-div;
  const scale=det/div, w=Array(rows.length).fill(0n);
  I.forEach((r,i)=>w[r]=coefs[i]/div);
  verify(rows,w,scale);
  return [scale,w];
}
function verify(rows,w,multiplier){
  const out=Array(432).fill(0n);
  for(let i=0;i<w.length;i++)if(w[i]!==0n)for(let j=0;j<432;j++)
    if(rows[i][j])out[j]+=BigInt(rows[i][j])*w[i];
  assert.deepEqual(out,target.map(t=>multiplier*t));
}

const root=__dirname, specs=JSON.parse(fs.readFileSync(path.join(root,'all-triple-recipes.json'),'utf8'));
const one=process.argv.indexOf('--single');
if(one!==-1){
 const i=Number(process.argv[one+1]),j=Number(process.argv[one+2]),r=specs[i].recipes[j];
 const rows=arithmeticRows(r.w), m=modularMinor(rows,r.prime,r.seed);
 assert.equal(m.ri.length,326);
 const [scale,weights]=solve(rows,m);
 assert.equal(String(scale),r.d);
 console.log(JSON.stringify({triple:specs[i].triple,recipe:j,scale:String(scale),
   nonzeroCoefficients:weights.filter(x=>x!==0n).length}));
}else{
 const spawn=require('node:child_process').spawnSync;
 const q=[1,2,4,8,9,13,15,16],seen=new Set(), results=[];
 for(let i=0;i<specs.length;i++){
  let d=0n;const s=specs[i];
  const orbit=new Set();
  for(const a of q)for(let b=0;b<17;b++){
   const t=s.triple.map(x=>(a*x+b)%17).sort((x,y)=>x-y).join(',');
   orbit.add(t);
  }
  for(const t of orbit){assert.ok(!seen.has(t));seen.add(t);}
  for(let j=0;j<s.recipes.length;j++){
   const r=s.recipes[j];
   const result=spawn(process.execPath,[__filename,'--single',String(i),String(j)],{encoding:'utf8'});
   assert.equal(result.status,0,String(result.stderr));
   const x=JSON.parse(result.stdout);
   assert.equal(x.scale,r.d);
   d=bezout(d,BigInt(x.scale))[0];assert.equal(String(d),r.g);
  }
  assert.equal(String(d),s.multiplier);
  assert.equal(34816n%d,0n);
  results.push({triple:s.triple,orbitSize:orbit.size,certificates:s.recipes.length,multiplier:String(d)});
 }
 assert.equal(seen.size,680);
 console.log(JSON.stringify({uniformMultiplier:34816,tripleCount:seen.size,results},null,2));
}

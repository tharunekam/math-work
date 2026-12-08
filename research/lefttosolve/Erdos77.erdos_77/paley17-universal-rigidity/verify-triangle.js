'use strict';

function arithmeticRows(window) {
 const vertices=Array.from({length:17},(_,i)=>i), rest=vertices.filter(i=>!window.includes(i)), residues=new Set([1,2,4,8,9,13,15,16]),power=[1,3,9,27,54,108,216], sz=m=>m.toString(2).replaceAll('0','').length;
 function determinant(a){let previous=1,sign=1;for(let k=0;k<a.length-1;k++){let j=k;while(j<a.length&&!a[j][k])j++;if(j===a.length)return 0;if(j!==k){[a[k],a[j]]=[a[j],a[k]];sign=-sign;}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let l=k+1;l<a.length;l++){let z=pivot*a[i][l],w=a[i][k]*a[k][l];if(!Number.isSafeInteger(z)||!Number.isSafeInteger(w)||!Number.isSafeInteger(z-w))throw Error('unsafe integer product');let v=(z-w)/previous;if(!Number.isSafeInteger(v))throw Error('inexact small Bareiss quotient');a[i][l]=v;}previous=pivot;}return sign*a.at(-1).at(-1);}
 const shifts=Array.from({length:128},(_,m)=>power.reduce((a,x,i)=>a+x*((m>>i)&1),0)),raw=[];
 for(let mask=0;mask<512;mask++)if(sz(mask)===5){const I=rest.filter((_,i)=>(mask>>i)&1),J=rest.filter((_,i)=>!((mask>>i)&1));
    raw.push(shifts.map((_,m)=>{let W=window.filter((_,i)=>!((m>>i)&1)),r=W.concat(I),c=W.concat(J);return determinant(r.map(i=>c.map(j=>Number(residues.has((j-i+17)%17)))));}));}
 return shifts.slice(0,8).flatMap(shift=>raw.map(r=>{let a=new Int16Array(432);r.forEach((v,i)=>a[shift+shifts[i]]=v);return a;}));
}
const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const base = process.argv[2] || path.join(__dirname, 'universal-rigidity.json');
const spec = JSON.parse(fs.readFileSync(base, 'utf8')).integral;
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
const primary=arithmeticRows(spec.window), alternate=arithmeticRows(spec.alternativeWindow);
const [a,wa]=solve(primary,spec.integerMinors[0]),[b,wb]=solve(primary,spec.integerMinors[1]);
const [c,wc]=solve(alternate,spec.prime53),[d,x,y]=bezout(a,b),[g,t,u]=bezout(d,c);
const w1=wa.map((v,i)=>t*(x*v+y*wb[i])),w2=wc.map(v=>u*v);
verify(primary,w1,t*d);verify(alternate,w2,u*c);
assert.equal(t*d+u*c,g);assert.equal(4352n%g,0n);
function sparse(w){return w.flatMap((v,i)=>v?[[i,String(v)]]:[]);}
console.log(JSON.stringify({rankCeiling:11,quadratic:[-4,-1,1],sites:[0,1,2],firstGcd:String(d),multiplier:String(g),fieldExceptions:[2,17],individualScales:[a,b,c].map(String),windows:[{sites:spec.window,weights:sparse(w1)},{sites:spec.alternativeWindow,weights:sparse(w2)}]},null,2));

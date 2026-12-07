import assert from 'node:assert/strict';

import {readFileSync} from 'node:fs';

import {cfField} from '../sadowski-two-branch-inputs/continued-fractions.mjs';

import {verifySectors} from './specializations.mjs';

function resultantCheck(){
 const mul=(a,b)=>{let c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return c};
 const roots=[[-8,-10,1],[-4,1],[2,1],[64,0,76,0,1],[0,1],[-40,-2,5],[-8,-4,1],[-6,1],[4,3]].map(a=>a.map(BigInt)),f=roots.reduce(mul,[1n]),g=f.slice(1).map((n,i)=>n*BigInt(i+1)),d=f.length+g.length-2,j=g.length-1,A=Array.from({length:d},(_,r)=>Array.from({length:d},(_,c)=>r<j?(f[c-r]||0n):(g[c-r+j]||0n)));
 let old=1n,sign=1n;for(let i=0;i<d-1;i++){let k=i;while(k<d&&A[k][i]===0n)k++;if(k===d)throw Error('repeated factor');if(k!==i){[A[i],A[k]]=[A[k],A[i]];sign=-sign}const a=A[i][i];for(let r=i+1;r<d;r++)for(let c=i+1;c<d;c++){let x=A[r][c]*a-A[r][i]*A[i][c];if(x%old)throw Error('Bareiss exact division');A[r][c]=x/old}old=a}
 let det=sign*A[d-1][d-1];if(det<0n)det=-det;const factors=[];for(let p of [2n,3n,5n,11n,23n,67n]){let e=0;while(det%p===0n){det/=p;e++}factors.push([String(p),e])}if(det!==1n)throw Error('bad support');return{radical:f.map(String),resultant:factors};
}

function geometricHalving(){
 const f=cfField(29),{ad,su,mu,m,sc,sqf,gd,dv}=f,D=[8,10,-1].map(m),G=[-40,-2,5].map(m),F=[64,0,76,0,1].map(m);
 const p=sc(mu(mu(mu(D,[-4,1].map(m)),[2,1]),F),6),q=sc(mu(mu(D,[0,1]),mu(G,G)),4);
 const A=[[0],[-56,2,1],[-24,-14,3]],X=A.map(v=>mu(mu(F,G),ad(D,v.map(m))));
 const raw=[[mu(p,q),sc(p,-1)],[p,mu(p,su(p,q))],...X.map(x=>[x,su(x,p)])];
 function offD(z){let u=sqf(z);return dv(u,gd(u,D))[0]}
 let classes=[[[],[]]],bad=[];for(let bits=0;bits<32;bits++){let t=[[1],[1]];for(let j=0;j<5;j++)if(bits>>j&1)for(let k=0;k<2;k++)t[k]=sqf(mu(t[k],raw[j][k]));let mask=t.map(offD);if(mask.every(v=>v.length===1))bad.push(bits)}return {prime:29,classes:32,zeroModuloD:bad,legs:raw.map(a=>a.map(offD))};
}

const cert=JSON.parse(readFileSync(new URL('./certificate.json',import.meta.url),'utf8'));

assert.deepEqual(resultantCheck(),cert.res);

assert.deepEqual(geometricHalving(),cert.torsionParity);

assert.deepEqual(cert.torsionParity.zeroModuloD,[0]);

console.log(JSON.stringify(verifySectors(cert),null,2));


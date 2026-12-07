'use strict';
function count(m){let n=0;while(m){m&=m-1;n++}return n}
function vertices(m){let out=[];while(m){let x=m&-m;out.push(31-Math.clz32(x));m-=x}return out}
function decode(line){const n=line.charCodeAt(0)-63,g=Array(n).fill(0);let k=0;for(let i=1;i<n;i++)for(let j=0;j<i;j++,k++)if((line.charCodeAt(1+Math.floor(k/6))-63)>>(5-k%6)&1){g[i]|=1<<j;g[j]|=1<<i}return g}
function edge(g,m){let z=0;for(let t=m;t;t&=t-1)z+=count(g[31-Math.clz32(t&-t)]&m);return z/2}
function triangles(g){return g.reduce((z,m)=>z+edge(g,m),0)/3}
function subgraph(g,m){const p=vertices(m);return p.map(i=>p.reduce((z,j,k)=>z|(((g[i]>>j)&1)<<k),0))}
function variance(g){return g.reduce((z,m)=>z+(count(m)-3)**2,0)}
function inputs(){const fs=require('fs'),path=require('path');return ['neighborhood-10.g6','antineighborhood-13.g6'].map(n=>fs.readFileSync(path.join(__dirname,n),'utf8').trim().split(/\n/).map(decode))}

const [A,B]=inputs(),f=A.map(variance),t=B.map(triangles),hist={},neg=[];
for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){const D=2*t[b]-30-f[a];if(D<=0){hist[D]=(hist[D]||0)+1;if(D===-4)neg.push([a,b])}}
const assert=require('assert/strict');
assert.deepEqual(hist,{'-4':1,'-2':351,0:3972});assert.deepEqual(neg,[[44,4430]]);
assert.deepEqual(t.map((x,i)=>x===18?i:-1).filter(i=>i>=0),[4430]);
const L=B[4430].map((m,i)=>8191&~(m|1<<i)),sig=L.map(m=>subgraph(L,m).map(count).sort().join(''));
function allowed(x,p){const out=new Set;for(let y=0;y<13;y++)if(sig[x]===sig[y])for(const q of vertices(L[y]))if(count(L[x]&L[p])===count(L[y]&L[q]))out.add(count(L[q]));return [...out].sort()}
assert.equal(L[6]>>8&1,1);assert.deepEqual(allowed(6,8),[6]);assert.deepEqual(allowed(8,6),[7]);
console.log(JSON.stringify({counts:hist,unique:neg,signature:sig}));

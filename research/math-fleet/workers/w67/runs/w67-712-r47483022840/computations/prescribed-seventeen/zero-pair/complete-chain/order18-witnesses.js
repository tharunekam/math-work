"use strict";
const {strict:assert}=require("node:assert");function witnesses(){const E=[];
for(let i=0;i<18;i++)for(let j=i+1;j<18;j++)for(let k=j+1;k<18;k++){const c=[0,0,0];for(const v of[i,j,k])c[Math.floor(v/6)]++;if(c.every(x=>x===1)||c.some((x,s)=>x===2&&c[(s+1)%3]===1))E.push((1<<i)|(1<<j)|(1<<k));}
assert.equal(E.length,486);const N=E.filter(e=>(e&3)===3);assert.equal(N.length,6);const out=[];
for(let c=0;c<=6;c++){const rem=new Set(N.slice(c)),X=new Set(E.filter(e=>!rem.has(e)));assert.equal(X.size,480+c);assert.equal([...X].filter(e=>(e&3)===3).length,c);let checked=0;for(let i=0;i<18;i++)for(let j=i+1;j<18;j++)for(let k=j+1;k<18;k++)for(let l=k+1;l<18;l++){const v=[i,j,k,l],Q=v.reduce((a,b)=>a|(1<<b),0);assert(v.some(w=>!X.has(Q^(1<<w))));checked++;}assert.equal(checked,3060);out.push({n:18,pair:[0,1],codegree:c,edges:X.size,checked});}return out;}
if(require.main===module)console.log(JSON.stringify(witnesses()));module.exports={witnesses};
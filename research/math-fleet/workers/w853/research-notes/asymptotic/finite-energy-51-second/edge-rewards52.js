"use strict";
const L=Number(process.argv[2]),n=51,p=require('./research-notes/asymptotic/exact-energy-path'),g=require('./gram-full.json'),ctx=require('./research-notes/asymptotic/edge-gram52').context(n,L,g);
p.visit(n,L,(i,keys,next,edges)=>{const h=ctx.layer(i,keys,next,edges),lines=[];for(let k=0;k<edges.length;k+=3)lines.push([keys[edges[k]],next[edges[k+1]],edges[k+2],h[k/3]].join(' '));console.log(lines.join('\n'));});

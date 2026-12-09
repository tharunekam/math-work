'use strict';
const {graphOrbits}=require('./diameter-blocks.cjs');
const {layout}=require('./primary-eight-one-outsider-edge.cjs');
const {catalogue}=require('./primary-ten-no-outsider-catalog.cjs');
const {orderedCatalogue}=require('./primary-ten-cyclic-outsiders.cjs');
const {solve}=require('./primary-ten-global-spokes.cjs');
const pop=m=>{let n=0;for(;m;m&=m-1)n++;return n;};
function analyzer(i){
 const D=graphOrbits(10,9,11)[i],q=layout(10,D),C=catalogue([197,200]),O=orderedCatalogue([197,200]),adj=Array(10).fill(0);
 for(const [a,b]of D){adj[a]|=1<<b;adj[b]|=1<<a;}
 const forbidden=[];
 for(let b=0;b<10;b++){
  const a=(b+9)%10,c=(b+1)%10;
  for(let v=0;v<10;v++)if(adj[a]&adj[b]&1<<v)
   for(let w=0;w<10;w++)if(adj[b]&adj[c]&1<<w)
    if(v===w||((adj[v]^adj[w])&~((1<<v)|(1<<w))))forbidden.push((1<<a)|(1<<b)|(1<<c));
 }
 const bad=Array.from({length:1024},(_,m)=>forbidden.some(t=>(m&t)===t));
 return H=>{
  const edges=q.H.filter((e,j)=>H>>j&1),covers=[];
  for(let c=0;c<1024;c++)if(pop(c)<=5&&edges.every(e=>e&c))covers.push({c,k:5-pop(c)});
  const stats={H,models:0,frequency:0,corner:0,smallCover:0,survivors:0},coverExamples=[],samples=[];
  const r=solve(i,H,C,true,O,(row,total)=>{
   stats.models++;
   if(total>31-D.length){stats.frequency++;return;}
   if(row.some(w=>bad[w])){stats.corner++;return;}
   const cover=covers.find(({c,k})=>row.reduce((s,w)=>s+Number((w&~c)!==0),0)<=k);
   if(cover){stats.smallCover++;if(coverExamples.length<2)coverExamples.push({row,cover});return;}
   stats.survivors++;if(samples.length<2)samples.push(row);
  });
  if(stats.models!==r.models||stats.models!==stats.frequency+stats.corner+stats.smallCover+stats.survivors)throw Error('partition');
  return {stats,coverExamples,samples};
 };
}
module.exports={analyzer};

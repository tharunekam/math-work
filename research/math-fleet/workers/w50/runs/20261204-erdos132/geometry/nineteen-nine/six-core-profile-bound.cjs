'use strict';
const {matrix}=require('./seven-core-transversal-index.cjs');
const {compile}=require('./six-core-exchange-index.cjs');
function profileBound(pattern,book,limit=3){
 const word=Array.from(pattern,Number),A=matrix(word,6),q=1+Math.max(...word),order=[0],old=word.reduce((m,c)=>m|1<<c,0);
 if(word.length!==15||q>6)throw Error('six marked sites with at most six labels required');
 while(order.length<6){let pick=-1,best=-1;for(let j=0;j<6;j++)if(!order.includes(j)){const v=[...order,j],colors=new Set();for(let a=0;a<v.length;a++)for(let b=a+1;b<v.length;b++)colors.add(A[v[a]][v[b]]);if(colors.size>best){best=colors.size;pick=j;}}order.push(pick);}
 const accepts=compile(A,order,book),spokes=[],profiles=[],nodes=Array(7).fill(0);
 function visit(mask){const h=spokes.length;nodes[h]++;if(!accepts(spokes))return;let missing=0;for(let c=0;c<7;c++)if(!(mask>>c&1))missing++;if(missing>6-h)return;
  if(h===6){if(mask===127){const v=Array(6);order.forEach((i,j)=>v[i]=spokes[j]);profiles.push(v.join(''));}return;}
  for(let c=0;c<7&&profiles.length<limit;c++){spokes.push(c);visit(mask|1<<c);spokes.pop();}
 }
 visit(old);return {word:word.join(''),q,order,nodes,profiles,exhaustive:profiles.length<limit,maximumWhenExhaustive:profiles.length<limit?6+profiles.length:null};
}
module.exports={profileBound};

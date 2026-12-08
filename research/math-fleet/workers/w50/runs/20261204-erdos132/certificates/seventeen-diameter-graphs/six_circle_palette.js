'use strict';
// A one-rare configuration of order >=17 cannot have a six-pin circle using <=6 lengths:
// geometry/six-concyclic-at-most-six-internal-distances.md, 445043b74b298eaee96d45b42a05d7c204832cdc.
function sixCirclePaletteTest(m){
 const pairs=[];let e=0;for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)pairs.push([1<<i|1<<j,e++]);
 const layouts=new Map(),pop=x=>{let n=0;for(;x;x&=x-1)n++;return n;};
 return function reject(domains,circles){
  for(const mask of circles||[]){if(pop(mask)!==6)continue;let edges=layouts.get(mask);if(!edges){edges=pairs.filter(([p])=>(p&mask)===p).map(a=>a[1]);layouts.set(mask,edges);}
   const sets=edges.map(k=>domains[k]);if(pop(sets.reduce((s,v)=>s|v,0))<7)return 'six-circle-internal-palette';
   const used=Array(8).fill(-1);
   function place(i,seen){for(let j=0;j<8;j++)if((sets[i]&(1<<j))&&!seen.has(j)){seen.add(j);if(used[j]<0||place(used[j],seen)){used[j]=i;return true;}}return false;}
   let n=0;for(let i=0;i<sets.length&&n<7;i++)if(place(i,new Set()))n++;if(n<7)return 'six-circle-palette-matching';
  }return null;
 };
}
module.exports={sixCirclePaletteTest};

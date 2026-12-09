'use strict';
function countGraphs(){
 const rows=[];
 for(let n=1;n<=7;n++){
  const edges=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)edges.push([a,b]);
  const row={n,examined:2**edges.length,eligible:0,maximum:0,maximizers:0,allMaximalSevenHaveSevenDoubleContacts:true};
  for(let mask=0;mask<2**edges.length;mask++){
   let size=0;
   for(let bits=mask;bits;bits&=bits-1)size++;
   if(size>n)continue;
   const degree=Array(n).fill(0),neighbors=Array.from({length:n},()=>[]),parent=Array.from({length:n},(_,i)=>i);
   function root(i){while(parent[i]!==i)i=parent[i];return i;}
   for(let k=0;k<edges.length;k++)if(mask&(1<<k)){
    const [a,b]=edges[k];degree[a]++;degree[b]++;neighbors[a].push(b);neighbors[b].push(a);parent[root(a)]=root(b);
   }
   const vertices=Array(n).fill(0),links=Array(n).fill(0);
   for(let v=0;v<n;v++){vertices[root(v)]++;links[root(v)]+=degree[v];}
   if(vertices.some((v,j)=>links[j]>2*v))continue;
   row.eligible++;
   const doubleContacts=neighbors.filter(N=>N.every(v=>degree[v]<=1)).length;
   const total=size+n+doubleContacts;
   if(total>2*n+Math.floor(n/2))throw Error('abstract counting bound failed');
   if(total>row.maximum){row.maximum=total;row.maximizers=0;}
   if(total===row.maximum)row.maximizers++;
   if(n===7&&total===17&&doubleContacts!==7)row.allMaximalSevenHaveSevenDoubleContacts=false;
  }
  rows.push(row);
 }
 return {rows,passed:true};
}
module.exports={run:countGraphs};
if(require.main===module)console.log(JSON.stringify(countGraphs()));

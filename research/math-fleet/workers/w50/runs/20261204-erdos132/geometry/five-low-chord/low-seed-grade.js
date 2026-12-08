'use strict';
function gradeLowSeed(B,points,mandatory,graphBuild) {
 const anchor=points.slice(0,mandatory),fixed=[];
 for(let i=0;i<mandatory;i++)for(let j=0;j<i;j++)fixed.push(B.dist(anchor[i],anchor[j]));
 function count(v){v.sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);let h=null,n=0;for(const a of v){if(h===null||a[0]>h){n++;h=a[1];}else if(a[1]>h)h=a[1];}return n;}
 const keep=points.slice(mandatory).filter(p=>count([...fixed,...anchor.map(q=>B.dist(q,p))])<=8);
 const graph=graphBuild(B,anchor.concat(keep),mandatory),{edge,base,init}=graph;
 if(init.size>8)throw Error('mandatory appearance is not an eight-distance set');
 const sizes={},second={},minRare={},bad=[];let max=mandatory,nodes=0;
 function visit(v,p,start){nodes++;max=Math.max(max,v.length);if(v.length>=17){const n=v.length,m=new Map();for(let i=1;i<n;i++)for(let j=0;j<i;j++){const h=edge[v[i]][v[j]];m.set(h,(m.get(h)||0)+1);}
  const a=[...m.values()].sort((a,b)=>a-b);sizes[n]=(sizes[n]||0)+1;second[n]=Math.max(second[n]||0,a[1]);minRare[n]=Math.min(minRare[n]??8,a.filter(x=>x<=n).length);if(a.length<2||a[1]>n)bad.push({v:v.slice(),a});}
  for(let i=start;i<edge.length;i++){if(v.length+edge.length-i<Math.min(max+1,17))break;const q=new Set(p);for(const j of v){q.add(edge[i][j]);if(q.size>8)break;}if(q.size<=8)visit([...v,i],q,i+1);}
 }
 visit(base,init,mandatory);return {positions:points.length,eligible:edge.length,nodes,max,sizes,second,minRare,bad};
}
module.exports={gradeLowSeed};

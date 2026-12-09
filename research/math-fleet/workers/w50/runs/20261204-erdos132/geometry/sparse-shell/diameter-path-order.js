'use strict';
/* A graph path of diameter segments has all signed turns in one direction: nonadjacent
   segments with four distinct ends cross. Candidate ranks of two-segment shortcuts
   compare the corresponding angles. See diameter-path-monotonicity.md. */
function pathOrder(m,diameters){
 const id=Array.from({length:m},()=>[]),adj=Array.from({length:m},()=>[]);let index=0;const D=new Set(diameters);
 for(let a=0;a<m;a++)for(let b=a+1;b<m;b++){id[a][b]=id[b][a]=index;if(D.has(index)){adj[a].push(b);adj[b].push(a);}index++;}
 const paths=[[],[]],min=x=>32-Math.clz32(x&-x),max=x=>32-Math.clz32(x);
 function walk(p){const k=p.length-1;
  if(k>=3&&p[0]<p[k]){const vars=[];for(let j=0;j+2<p.length;j++)vars.push(id[p[j]][p[j+2]]);paths[k-3].push({vars,out:id[p[0]][p[k]]});}
  if(k<4)for(const j of adj[p[k]])if(!p.includes(j))walk(p.concat(j));
 }for(let i=0;i<m;i++)walk([i]);
 function shape(lo,hi){
  if(lo.length===2)return [[-Math.max(...hi),-Math.min(...hi)],[-Math.max(...lo),-Math.min(...lo)]];
  return [[Math.min(lo[0],lo[2]),-hi[1],Math.max(lo[0],lo[2])],[Math.min(hi[0],hi[2]),-lo[1],Math.max(hi[0],hi[2])]];
 }
 function step(d){let changed=false;
  for(const list of paths){const data=list.map(p=>shape(p.vars.map(i=>min(d[i])),p.vars.map(i=>max(d[i]))));
   for(let i=0;i<list.length;i++)for(let j=0;j<list.length;j++)if(i!==j){
    const a=data[i][1],b=data[j][0];if(!a.every((v,k)=>v<=b[k]))continue;
    const x=list[i].out,y=list[j].out,A=d[x],B=d[y],strict=a.some((v,k)=>v<b[k]);
    if(x===y&&strict)return {ok:false,rule:'diameter-path-self'};
    if(x===y)continue;
    const al=A&((1<<(max(B)-(strict?1:0)))-1),bl=B&~((1<<(min(A)-(strict?0:1)))-1);
    if(!al||!bl)return {ok:false,rule:'diameter-path-order'};
    if(al!==A||bl!==B){d[x]=al;d[y]=bl;changed=true;}
   }
  }return {ok:true,changed};
 }return step;
}
module.exports={pathOrder};

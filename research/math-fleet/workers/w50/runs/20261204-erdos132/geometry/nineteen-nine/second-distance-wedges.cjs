'use strict';
// Five sites with D <= sqrt(2) L forbid an L-star of size three
// whose two leaves have a common D-mate V at distance at most L from its center.
function secondDistanceWedges(n,edges,K=9){
 const id=Array.from({length:n},()=>Array(n).fill(-1)),D=Array.from({length:n},()=>new Set());let index=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)id[a][b]=id[b][a]=index++;
 for(const[a,b]of edges){D[a].add(b);D[b].add(a);}
 // Two induced disjoint diameter edges imply D^2 <= 2 L^2 by the cross-squared-distance identity.
 const enabled=edges.some(([a,b],i)=>edges.slice(i+1).some(([c,d])=>new Set([a,b,c,d]).size===4&&![a,b].some(x=>D[x].has(c)||D[x].has(d))));
 const forbidden=Array.from({length:n},()=>new Map());
 if(enabled)for(let v=0;v<n;v++){const neighbors=[...D[v]];
  for(let i=0;i<neighbors.length;i++)for(let j=0;j<i;j++){
   const a=neighbors[j],b=neighbors[i];if(D[a].has(b))continue;
   for(let u=0;u<n;u++)if(u!==v&&u!==a&&u!==b&&!D[u].has(v)){
    const tag=Math.min(a,b)*n+Math.max(a,b);forbidden[u].set(tag,[a,b]);
   }
  }
 }
 const L=1<<(K-2);
 const grade=dom=>{let changed=false;
  function remove(e){if(!(dom[e]&L))return true;const q=dom[e]&~L;if(!q)return false;dom[e]=q;changed=true;return true;}
  for(let u=0;u<n;u++){
   let count=0;for(let x=0;x<n;x++)if(x!==u&&dom[id[u][x]]===L)count++;
   if(count<2)continue;
   for(const[a,b]of forbidden[u].values()){
    const left=id[u][a],right=id[u][b],A=dom[left]===L,B=dom[right]===L;
    if(A&&B){if(count>2)return {ok:false,rule:'second-distance-common-diameter'};
     for(let x=0;x<n;x++)if(x!==u&&x!==a&&x!==b&&!remove(id[u][x]))return {ok:false,rule:'second-distance-common-diameter'};
    }else if(A&&!remove(right)||B&&!remove(left))return {ok:false,rule:'second-distance-common-diameter'};
   }
  }
  return {ok:true,changed};
 };
 grade.enabled=enabled;return grade;
}
module.exports={secondDistanceWedges};

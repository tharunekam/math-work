export function buildContactDags(tiles,options={}){
 const side=options.side??470,n=tiles.length,ratio=options.numerator??1,D=options.denominator??1;
 let randomState=options.seed??101;
 function random(){randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;return randomState/4294967296;}
 const order=[0,1].map(d=>Array.from({length:n},(_,i)=>i).sort((a,b)=>2*tiles[a][d+1]+tiles[a][d+3]-2*tiles[b][d+1]-tiles[b][d+3]||a-b));
 const rank=order.map(o=>{const t=new Uint16Array(n);o.forEach((u,j)=>t[u]=j);return t;});
 const incoming=Array.from({length:2},()=>Array.from({length:n},()=>[]));
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const gaps=[0,1].map(d=>Math.min(tiles[i][d+1]+tiles[i][d+3]-tiles[j][d+1],tiles[j][d+1]+tiles[j][d+3]-tiles[i][d+1]));
  let d=gaps[0]<=gaps[1]?0:1;if(gaps[0]<=0&&gaps[1]<=0&&random()<(options.diagonal??.25))d=1-d;
  const [u,v]=rank[d][i]<rank[d][j]?[i,j]:[j,i];incoming[d][u].push(v);
 }
 const ds=incoming.map((out,d)=>{
  const words=(n+31)>>5,reach=new Uint32Array(words*n),pred=Array.from({length:n},()=>[]);
  for(let j=n-1;j>=0;j--){const u=order[d][j],off=u*words;
   for(const v of out[u].sort((a,b)=>rank[d][a]-rank[d][b])){const pos=off+(v>>5),bit=1<<(v&31);if(reach[pos]&bit)continue;
    reach[pos]|=bit;pred[rank[d][v]].push(u);for(let k=0;k<words;k++)reach[off+k]|=reach[v*words+k];}
  }
  const starts=new Uint16Array(n+1),p=[];for(let j=0;j<n;j++){starts[j]=p.length;p.push(...pred[j]);}starts[n]=p.length;
  return{starts,p:Uint16Array.from(p)};
 });

 return {order,ds};
}

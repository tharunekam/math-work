export function cycleNeighborhood(tiles,options={}){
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
 const lab=tiles.map(t=>t[0]),rot=tiles.map(t=>t[3]>t[4]?1:0),e=[new Int32Array(n),new Int32Array(n)],origin=[new Int32Array(n),new Int32Array(n)];
 let checked=0,eligible=0,best=null,min=Infinity;
 const feasibleMoves=[];let accepted=0;
 function visit(change){
  const l=[0,0];for(let d=0;d<2;d++){
   const {starts,p}=ds[d];for(let h=0;h<n;h++){const u=order[d][h];let low=0;
    for(let j=starts[h];j<starts[h+1];j++)low=Math.max(low,e[d][p[j]]);
    origin[d][u]=low;e[d][u]=low+lab[u]*D+ratio*(d?1-rot[u]:rot[u]);l[d]=Math.max(l[d],e[d][u]);
   }
  }
  checked++;const x=Math.max(0,l[0]-side*D),y=Math.max(0,l[1]-side*D);let z=1000*Math.max(x,y)+x+y,shared=[];
  if(!z){
   eligible++;const slack=[];
   for(let d=0;d<2;d++){const back=new Int32Array(n),{starts,p}=ds[d];
    for(let j=n-1;j>=0;j--){const u=order[d][j],tail=back[u]+D*lab[u]+ratio*(d?1-rot[u]:rot[u]);
     for(let m=starts[j];m<starts[j+1];m++){const v=p[m];back[v]=Math.max(back[v],tail);}}
    slack.push(Array.from(back,(a,i)=>side*D-e[d][i]-a));
   }
   for(let i=0;i<n;i++)if(slack[0][i]===0&&slack[1][i]===0)shared.push(lab[i]);z=shared.length;if(change.length&&feasibleMoves.length<(options.limit??300))feasibleMoves.push({change:change.slice(),shared:shared.length});
  }
  if(z<min){min=z;best={extents:l.map(a=>a/D),shared,change:change.slice(),board:tiles.map((_,i)=>[lab[i],origin[0][i]/D,origin[1][i]/D,lab[i]+ratio*rot[i]/D,lab[i]+ratio*(1-rot[i])/D])};}
 }
 visit([]);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const a=lab[i],b=lab[j];lab[i]=b;lab[j]=a;visit([i,j]);lab[i]=a;lab[j]=b;
  for(let k=0;k<j;k++){const c=lab[k];if(Math.max(a,b,c)-Math.min(a,b,c)>(options.range??1000))continue;
   lab[i]=b;lab[j]=c;lab[k]=a;visit([i,j,k]);lab[i]=c;lab[j]=a;lab[k]=b;visit([i,k,j]);lab[i]=a;lab[j]=b;lab[k]=c;}
 }
 return {checked,eligible,best,feasibleMoves,numerator:ratio,denominator:D};
}
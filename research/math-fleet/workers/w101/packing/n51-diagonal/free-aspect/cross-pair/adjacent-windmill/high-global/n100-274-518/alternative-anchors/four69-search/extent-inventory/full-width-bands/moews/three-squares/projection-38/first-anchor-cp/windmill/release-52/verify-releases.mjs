export function rasterComponents(board,side){
 const n=board.length,grid=new Int16Array(side*side).fill(-1),R=board.map(b=>[b[3]*b[4],b[1],b[2],b[1]+b[3],b[2]+b[4]]);
 for(let i=0;i<n;i++){const [_,x,y,w,h]=board[i];for(let yy=y;yy<y+h;yy++)grid.fill(i,yy*side+x,yy*side+x+w);}
 for(let u=0;u<grid.length;u++)if(grid[u]<0){const id=R.length,q=[u];grid[u]=id;let x0=side,y0=side,x1=0,y1=0;for(let a=0;a<q.length;a++){
  const t=q[a],x=t%side,y=Math.floor(t/side);x0=Math.min(x,x0);y0=Math.min(y,y0);x1=Math.max(x1,x+1);y1=Math.max(y1,y+1);
  for(const v of[x?t-1:-1,x+1<side?t+1:-1,y?t-side:-1,y+1<side?t+side:-1])if(v>=0&&grid[v]<0){grid[v]=id;q.push(v);}}
  R.push([q.length,x0,y0,x1,y1]);}
 const links=R.map(()=>new Set());for(let i=0;i<grid.length;i++){const a=grid[i];if(i%side+1<side&&a!==grid[i+1]){links[a].add(grid[i+1]);links[grid[i+1]].add(a);}if(i+side<grid.length&&a!==grid[i+side]){links[a].add(grid[i+side]);links[grid[i+side]].add(a);}}
 return {R,links:links.map(x=>Array.from(x))};
}
export function enumeratePacking(board,side,missing,topology,mask) {
 const n=board.length,{R,links}=topology,open=new Uint8Array(R.length),pool=[missing],fixed=[];let m=mask;
 for(let i=0;i<n;i++,m>>=1n){if(m&1n){open[i]=1;pool.push(board[i][0]);}else fixed.push(board[i]);}open.fill(1,n);
 const sum=new Int32Array(1<<pool.length);for(let t=1;t<sum.length;t++){let bit=t&-t;sum[t]=sum[t^bit]+pool[31-Math.clz32(bit)]*(pool[31-Math.clz32(bit)]+1);}
 const C=[];for(let i=0;i<open.length;i++)if(open[i]){open[i]=0;let q=[i],area=0,x0=side,y0=side,x1=0,y1=0;for(let t=0;t<q.length;t++){let v=q[t],[a,l,b,r,e]=R[v];area+=a;x0=Math.min(l,x0);y0=Math.min(b,y0);x1=Math.max(r,x1);y1=Math.max(e,y1);for(const z of links[v])if(open[z]){open[z]=0;q.push(z);}}
  let w=x1-x0,h=y1-y0,eligible=0,ways=[];for(let j=0;j<pool.length;j++){let k=pool[j];if(k<=Math.min(w,h)&&k<Math.max(w,h))eligible|=1<<j;}
  for(let sub=eligible;sub;sub=(sub-1)&eligible)if(sum[sub]===area)ways.push(sub);if(!ways.length)return{stage:0};C.push(ways);
 }
 C.sort((a,b)=>a.length-b.length);function assign(i,used){if(i===C.length)return true;for(const opt of C[i])if(!(opt&used)&&assign(i+1,used|opt))return true;return false;}
 if(!assign(0,0))return{stage:1};
 let visits=0;
 function search(placed,left){
   visits++;if(!left.length)return placed;
   const rows=[...new Set([0,...placed.map(r=>r[2]+r[4]).filter(y=>y<side)])].sort((a,b)=>a-b);let x=0,y=0,gap=false;
   for(let yy of rows){x=0;let row=placed.filter(r=>r[2]<=yy&&yy<r[2]+r[4]).sort((a,b)=>a[1]-b[1]);for(const item of row){if(x<item[1])break;x=item[1]+item[3];}if(x<side){y=yy;gap=true;break;}}
   if(!gap)throw Error('unexpected exhaustion');
   for(let i=0;i<left.length;i++)for(let r=0;r<=1;r++){const k=left[i],w=k+r,h=k+1-r;if(x+w>side||y+h>side)continue;let okay=placed.every(a=>a[1]+a[3]<=x||x+w<=a[1]||a[2]+a[4]<=y||y+h<=a[2]);if(!okay)continue;const ans=search(placed.concat([[k,x,y,w,h]]),left.filter((_,j)=>i!==j));if(ans)return ans;}
   return null;
 }
 return {stage:2,get result(){const packing=search(fixed,pool);return {packing,visits};}};
}

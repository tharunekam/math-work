/** Optimize one coordinate of every tile at once, with the other fixed.
 * Each integer coordinate is represented by nested threshold cuts. */
class CutNetwork{
  constructor(n){this.edges=Array.from({length:n},()=>[]);this.level=new Int32Array(n);this.next=new Int32Array(n);}
  edge(a,b,cap){
    if(a===b||cap===0)return;
    const u={to:b,cap,rev:this.edges[b].length},v={to:a,cap:0,rev:this.edges[a].length};
    this.edges[a].push(u);this.edges[b].push(v);
  }
  layers(s,t){
    const levels=this.level;levels.fill(-1);levels[s]=0;const q=[s];
    for(let k=0;k<q.length;k++){const u=q[k];for(const e of this.edges[u])if(e.cap>0&&levels[e.to]<0){levels[e.to]=levels[u]+1;q.push(e.to);}}
    return levels[t]>=0;
  }
  push(u,t,bound){
    if(u===t)return bound;
    const es=this.edges[u];for(;this.next[u]<es.length;this.next[u]++){
      const e=es[this.next[u]];
      if(e.cap<=0||this.level[e.to]!==this.level[u]+1)continue;
      const sent=this.push(e.to,t,Math.min(bound,e.cap));
      if(sent>0){e.cap-=sent;this.edges[e.to][e.rev].cap+=sent;return sent;}
    }
    return 0;
  }
  solve(s,t){
    let flow=0;
    while(this.layers(s,t)){this.next.fill(0);let x;while((x=this.push(s,t,1e15))>0)flow+=x;}
    return flow;
  }
}
function solveAxis(tiles,side,axis,radius,weights=null,anchors=null){
  const n=tiles.length,other=3-axis,lo=[],hi=[],base=[];let id=2;
  for(let i=0;i<n;i++){
    const p=tiles[i];lo[i]=Math.max(0,p[axis]-radius);hi[i]=Math.min(side-p[axis+2],p[axis]+radius);
    base[i]=id;id+=hi[i]-lo[i];
  }
  const net=new CutNetwork(id),s=0,t=1;
  function bit(i,v){return v<=lo[i]?s:v>hi[i]?t:base[i]+v-lo[i]-1;}
  const hard=1e12;
  for(let i=0;i<n;i++){
    for(let v=lo[i]+1;v<=hi[i];v++){
      if(v>lo[i]+1)net.edge(bit(i,v),bit(i,v-1),hard);
      if(anchors){if(v<=anchors[i])net.edge(s,bit(i,v),1);else net.edge(bit(i,v),t,1);}
    }
  }
  const scale=anchors?2*n*radius+1:1;
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    const a=tiles[i],b=tiles[j];
    const cross=Math.min(a[other]+a[other+2],b[other]+b[other+2])-Math.max(a[other],b[other]);
    if(cross<=0)continue;
    let left=i,right=j;
    if(2*a[axis]+a[axis+2]>2*b[axis]+b[axis+2]){left=j;right=i;}
    const width=tiles[left][axis+2];
    // One unit is paid wherever left+width >= v and right < v.
    for(let v=lo[right]+1;v<=hi[left]+width;v++)
      net.edge(bit(left,v-width),bit(right,v),cross*(weights?weights[i][j]:1)*scale);
  }
  const flow=net.solve(s,t),result=tiles.map(t=>t.slice());
  for(let i=0;i<n;i++){
    let x=lo[i];while(x<hi[i]&&net.level[bit(i,x+1)]>=0)x++;
    result[i][axis]=x;
  }
  return {tiles:result,flow};
}
function axisObjective(tiles,coords,axis,weights=null){
  const oth=3-axis;let total=0;
  for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++){
    const a=tiles[i],b=tiles[j],cross=Math.min(a[oth]+a[oth+2],b[oth]+b[oth+2])-Math.max(a[oth],b[oth]);
    if(cross<=0)continue;
    const first=2*a[axis]+a[axis+2]<=2*b[axis]+b[axis+2]?i:j,second=first===i?j:i;
    total+=cross*(weights?weights[i][j]:1)*Math.max(0,coords[first]+tiles[first][axis+2]-coords[second]);
  }
  return total;
}
export {CutNetwork,solveAxis,axisObjective};

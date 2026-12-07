// Minimize weighted violations of the chosen pair orders on one axis. Positions
// are integer and bounded. A source-side vertex (i,t) means start[i] >= t.
// Each edge of unit-index t counts one violated cell of the directed separation
// i+w_i <= j. A single minimum cut optimizes all rectangle starts jointly.
function buildNetwork(count) {
  const head = new Int32Array(count).fill(-1), to = [], next = [], capacity = [];
  function edge(u,v,c) {
    if (!c || u === v) return;
    to.push(v,u); next.push(head[u],head[v]); capacity.push(c,0);
    head[u] = to.length-2; head[v] = to.length-1;
  }
  function cut(source,sink) {
    const level = new Int32Array(count), queue = new Int32Array(count);
    let value = 0, phases = 0;
    while (true) {
      level.fill(-1); level[source]=0; queue[0]=source;
      let front=0, back=1;
      while (front<back) {
        const u=queue[front++];
        for (let e=head[u]; e>=0; e=next[e]) {
          const v=to[e];
          if (capacity[e]>0 && level[v]===-1) {
            level[v]=level[u]+1; queue[back++]=v;
          }
        }
      }
      if (level[sink]<0) return {value, level, phases};
      phases++;
      const cursor = head.slice();
      function send(u,limit) {
        if (u===sink) return limit;
        for (let e=cursor[u];e>=0;e=next[e]) {
          cursor[u]=e;
          if (capacity[e]>0 && level[to[e]]===level[u]+1) {
            const f=send(to[e],Math.min(limit,capacity[e]));
            if(f){capacity[e]-=f;capacity[e^1]+=f;return f;}
          }
          cursor[u]=next[e];
        }
        return 0;
      }
      let flow;
      while ((flow=send(source,Number.MAX_SAFE_INTEGER))>0) value+=flow;
    }
  }
  return {edge,cut};
}

export function optimizeStarts(lengths, lower, upper, orders) {
  const n = lengths.length, base=[], hard=1+orders.reduce((sum,[i,j,w])=>
    sum+w*Math.max(0,upper[i]+lengths[i]-lower[j]),0);
  let count=2;
  for(let i=0;i<n;i++){
    if(!Number.isInteger(lower[i])||!Number.isInteger(upper[i])||lower[i]>upper[i])throw Error("Invalid start window");
    base[i]=count; count+=upper[i]-lower[i];
  }
  if(!Number.isSafeInteger(hard))throw Error("Cut capacity overflow");
  const source=0,sink=1, net=buildNetwork(count);
  function flag(i,t){
    if(t<=lower[i])return source;
    if(t>upper[i])return sink;
    return base[i]+t-lower[i]-1;
  }
  for(let i=0;i<n;i++)for(let t=lower[i]+2;t<=upper[i];t++)net.edge(flag(i,t),flag(i,t-1),hard);
  for(const [i,j,w] of orders){
    if(!Number.isSafeInteger(w)||w<0)throw Error("Invalid edge weight");
    for(let t=lower[j]+1;t<=upper[i]+lengths[i];t++){
      const u=flag(i,t-lengths[i]),v=flag(j,t);
      if(u!==sink && v!==source)net.edge(u,v,w);
    }
  }
  const {value,level,phases}=net.cut(source,sink);
  const starts=lower.map((a,i)=>{
    let k=a;
    while(k<upper[i] && level[flag(i,k+1)]>=0)k++;
    return k;
  });
  const cost=orders.reduce((s,[i,j,w])=>s+w*Math.max(0,starts[i]+lengths[i]-starts[j]),0);
  if(cost!==value)throw Error("Cut does not reproduce the integer separation cost");
  return {starts,cost,phases};
}

export function overlap(tiles) {
  let sum=0;
  for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++){
    const [,x,y,w,h]=tiles[i],[,u,v,a,b]=tiles[j];
    sum+=Math.max(0,Math.min(x+w,u+a)-Math.max(x,u))*Math.max(0,Math.min(y+h,v+b)-Math.max(y,v));
  }
  return sum;
}

export function coordinateCut(side, tiles, axis, radius, options={}) {
  const isX=axis==="x", along=isX?1:2, across=isX?2:1, length=isX?3:4, breadth=isX?4:3;
  const lower=[],upper=[],lengths=[],orders=[];
  for(let i=0;i<tiles.length;i++){
    const p=tiles[i];
    lengths[i]=p[length];
    lower[i]=Math.max(0,p[along]-radius); upper[i]=Math.min(side-p[length],p[along]+radius);
    for(let j=0;j<i;j++){
      const q=tiles[j];
      const h=Math.min(p[across]+p[breadth],q[across]+q[breadth])-Math.max(p[across],q[across]);
      if(h<=0)continue;
      const pair=Math.min(p[0],q[0])+","+Math.max(p[0],q[0]);
      let first=p[along]*2+p[length]<q[along]*2+q[length] || (p[along]*2+p[length]===q[along]*2+q[length] && p[0]<q[0]);
      if(options.reverse?.has(pair))first=!first;
      orders.push(first?[i,j,h*(options.weights?.get(pair)??1)]:[j,i,h*(options.weights?.get(pair)??1)]);
    }
  }
  const sol=optimizeStarts(lengths,lower,upper,orders);
  const out=tiles.map((p,i)=>{const q=p.slice();q[along]=sol.starts[i];return q;});
  return {tiles:out,cost:sol.cost,phases:sol.phases,overlap:overlap(out)};
}

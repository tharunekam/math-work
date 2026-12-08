// Normalize an occupied singleton norm-one edge to the positions 0 and 1.
function localGraph(mode){
 const P=7,Q=49,N=2401,mod=(x,n)=>(x%n+n)%n,V=Array.from({length:N},(_,i)=>i),xy=V.map(i=>[i%Q,i/Q|0]),digit=xy.map(([x,y])=>x%P+P*(y%P)),moved=xy.map(([x,y])=>x>=P||y>=P);
 const table=Array.from({length:N},()=>new Uint8Array(N));
 for(let i=0;i<N;i++)for(let j=0;j<i;j++){
  const [x,y]=xy[i],[X,Y]=xy[j],a=x%P-X%P,b=y%P-Y%P;
  const h=mode==='ring'?mod((x-X)**2+(y-Y)**2,Q):mod(a*a+b*b,P)+P*mod(2*a*((x/P|0)-(X/P|0))+2*b*((y/P|0)-(Y/P|0)),P);
  table[i][j]=table[j][i]=h;
 }
 const bins=Array.from({length:Q*Q},()=>[]);
 for(const x of V)bins[table[x][0]*Q+table[x][1]].push(x);
 return {P,Q,V,digit,moved,table,bins};
}
function liftQuotas(mode,span=[0,49],size=19,U=[1,3,4],only=null){
 const {P,Q,V,digit,moved,table,bins}=localGraph(mode),buckets=h=>Array.from({length:7},(_,i)=>h+7*i),two=h=>buckets(h).flatMap((a,i)=>buckets(h).slice(i+1).map(b=>[a,b]));
 const stats={mode,span,palettes:0,maxVertices:0,cores:0,nodes:0,passing:0},examples=[];
 function complete(candidates,need,adj,chosen){
  stats.nodes++;if(!need)return chosen.slice();if(candidates.length<need)return null;
  const order=[],bounds=[];let open=candidates,c=0;
  while(open.length){const independent=[],rest=[];c++;
    for(const x of open){if(independent.some(y=>adj[x][y]))rest.push(x);else{independent.push(x);order.push(x);bounds.push(c);}}
    open=rest;
  }
  for(let i=order.length-1;i>=0;i--){if(bounds[i]<need)return null;
    const x=order[i],next=[];for(let j=0;j<i;j++)if(adj[x][order[j]])next.push(order[j]);
    if(next.length<need-1)continue;chosen.push(x);const hit=complete(next,need-1,adj,chosen);if(hit)return hit;chosen.pop();
  }return null;
 }
 function test(palette){
  stats.palettes++;const good=new Uint8Array(Q);for(const h of palette)good[h]=1;
  const v=[];for(const a of palette)for(const b of palette)for(const w of bins[Q*a+b])v.push(w);
  const n=v.length;stats.maxVertices=Math.max(n,stats.maxVertices);
  if(n<size-2)return;
  const A=Array.from({length:n},()=>new Uint8Array(n)),degree=new Int16Array(n),queue=[],active=new Uint8Array(n).fill(1);
  for(let i=0;i<n;i++){const row=table[v[i]];for(let j=0;j<i;j++)if(good[row[v[j]]]){A[i][j]=A[j][i]=1;degree[i]++;degree[j]++;}}
  for(let i=0;i<n;i++)if(degree[i]<size-3){queue.push(i);active[i]=0;}
  for(let z=0;z<queue.length;z++){const a=queue[z];for(let j=0;j<n;j++)if(active[j]&&A[a][j]&&--degree[j]<size-3){active[j]=0;queue.push(j);}}
  const cur=[];for(let i=0;i<n;i++)if(active[i])cur.push(i);if(cur.length<size-2)return;
  stats.cores++;
  let hit=null;
  if(mode==='ring')hit=complete(cur,size-2,A,[]);
  else{
    const removed=new Set();
    for(const i of cur)if(moved[v[i]]){removed.add(i);hit=complete(cur.filter(j=>!removed.has(j)&&A[i][j]),size-3,A,[i]);if(hit)break;}
  }
  if(hit){const w=[0,1,...hit.map(i=>v[i])];if(w.length!==size)throw Error('witness size');
   for(let i=0;i<w.length;i++)for(let j=0;j<i;j++)if(!good[table[w[i]][w[j]]])throw Error('witness edge');
   stats.passing++;examples.push({palette,points:w});}
 }
 if(only){for(const p of only)test(p);}else{
 const split=[1,2,3,4,5,6].filter(x=>!U.includes(x));if(U[0]!==1||U.length!==3||split.length!==3)throw Error('expected three singleton banks including norm one');
 for(let f=span[0];f<span[1];f++){const c=U[1]+7*(f%7),d=U[2]+7*(f/7|0);
  for(const b of two(split[0]))for(const e of two(split[1]))for(const g of two(split[2]))test([1,...b,c,d,...e,...g]);}
 }
 return {stats,examples};
}

const mode=process.argv[2]||'ring',U=(process.argv[3]||'134').split('').map(Number),size=Number(process.argv[4]||19),a=Number(process.argv[5]||0),b=Number(process.argv[6]||49);
if(!['ring','tangent'].includes(mode)||!Number.isInteger(a)||!Number.isInteger(b)||a<0||b>49||a>=b)throw Error('invalid scope');
console.log(JSON.stringify(liftQuotas(mode,[a,b],size,U),null,2));

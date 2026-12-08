// Normalize an occupied singleton norm-one edge to the positions 0 and 1.
export function localGraph(mode){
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
export function fastPalettes(mode,span,size,U,only=null,onHit=null){
 const {table,bins,moved}=localGraph(mode),Q=49,H=[1,2,3,4,5,6],split=H.filter(x=>!U.includes(x)),opt=split.map(h=>Array.from({length:7},(_,i)=>Array.from({length:6-i},(_,j)=>[h+7*i,h+7*(i+j+1)])).flat());
 const stats={mode,span,size,U,palettes:0,cores:0,nodes:0,passing:0,maxVertices:0},examples=[],good=new Uint8Array(49),degree=new Int16Array(2401),active=new Uint8Array(2401),queue=new Uint16Array(2401),vs=new Uint16Array(2401);
 let cap=0,W=0,A,alive,ordered,bounds,rest,avail,next;const chosen=[];let currentPalette;
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 // Reuse the adjacency matrix and per-depth work vectors between palettes.
 function prepare(n){if(n<=cap)return;cap=Math.max(32,2**Math.ceil(Math.log2(n)));W=Math.ceil(cap/32);A=new Uint32Array(cap*W);alive=new Uint32Array(W);
  const make=ctor=>Array.from({length:size},()=>new ctor(W));rest=make(Uint32Array);avail=make(Uint32Array);next=make(Uint32Array);
  ordered=Array.from({length:size},()=>new Uint16Array(cap));bounds=Array.from({length:size},()=>new Uint16Array(cap));}
 // Each color is independent. At most one vertex of it can extend a clique.
 function clique(mask,need,depth){
  stats.nodes++;if(need===0){if(onHit){onHit(currentPalette,[0,1,...chosen.map(i=>vs[i])]);return false;}return true;}let count=0;for(let w=0;w<W;w++)count+=pop(mask[w]);if(count<need)return false;
  const r=rest[depth],a=avail[depth],ids=ordered[depth],cnum=bounds[depth],child=next[depth];r.set(mask);
  let l=0,c=0;while(l<count){c++;a.set(r);for(let w=0;w<W;w++)while(a[w]){
   const bit=a[w]&-a[w],i=32*w+31-Math.clz32(bit),row=i*W;r[w]^=bit;a[w]^=bit;ids[l]=i;cnum[l++]=c;
   for(let j=w;j<W;j++)a[j]&=~A[row+j];
  }}
  for(let k=l-1;k>=0;k--){if(cnum[k]<need)return false;const i=ids[k],w=i>>>5;mask[w]&=~(1<<(i%32));for(let j=0;j<W;j++)child[j]=mask[j]&A[i*W+j];
   chosen.push(i);if(clique(child,need-1,depth+1))return true;chosen.pop();
  }return false;
 }
 function test(P){currentPalette=P;stats.palettes++;good.fill(0);for(const h of P)good[h]=1;let n=0;for(const x of P)for(const y of P)for(const w of bins[Q*x+y])vs[n++]=w;
 stats.maxVertices=Math.max(stats.maxVertices,n);if(n<size-2)return;prepare(n);A.fill(0,0,n*W);degree.fill(0,0,n);active.fill(1,0,n);
 for(let i=0;i<n;i++){const row=table[vs[i]],pos=i*W,ib=1<<(i%32),iw=i>>>5;
  for(let j=0;j<i;j++)if(good[row[vs[j]]]){A[pos+(j>>>5)]|=1<<(j%32);A[j*W+iw]|=ib;degree[i]++;degree[j]++;}}
 let q=0;for(let i=0;i<n;i++)if(degree[i]<size-3){queue[q++]=i;active[i]=0;}
 for(let k=0;k<q;k++){const t=queue[k];for(let w=0;w<W;w++){let edge=A[t*W+w];while(edge){const b=edge&-edge;edge^=b;const j=w*32+31-Math.clz32(b);if(active[j]&&--degree[j]<size-3){active[j]=0;queue[q++]=j;}}}}
 if(n-q<size-2)return;stats.cores++;alive.fill(0);for(let i=0;i<n;i++)if(active[i])alive[i>>>5]|=1<<(i%32);chosen.length=0;let ok=false;
 if(mode==='ring')ok=clique(alive,size-2,0);else for(let i=0;i<n;i++)if(active[i]&&moved[vs[i]]){alive[i>>>5]&=~(1<<(i%32));const mask=next[0];for(let j=0;j<W;j++)mask[j]=alive[j]&A[i*W+j];chosen.push(i);ok=clique(mask,size-3,1);if(ok)break;chosen.pop();}
 if(ok){const points=[0,1,...chosen.map(i=>vs[i])];if(points.length!==size||points.some((v,j)=>points.slice(0,j).some(w=>!good[table[v][w]])))throw Error('invalid witness');stats.passing++;examples.push({palette:P,points});}
 }
 if(only){for(const P of only)test(P);return {stats,examples};}
 // Normalize the first nonzero singleton tangent correction, or the split-code tuple if both vanish.
 for(let f=span[0];f<span[1];f++){const u=f%7,v=f/7|0;if(mode==='tangent'&&(u?u!==1:v>1))continue;
 const c=U[1]+7*u,d=U[2]+7*v;for(const b of opt[0])for(const e of opt[1])for(const g of opt[2]){if(mode==='tangent'&&!u&&!v){
 const values=[...b,...e,...g].map(t=>t/7|0),key=values.join('');
 if(H.some(k=>[0,2,4].flatMap(j=>values.slice(j,j+2).map(x=>x*k%7).sort((a,b)=>a-b)).join('')<key))continue;
 }test([1,c,d,...b,...e,...g]);}}
 return {stats,examples};
}
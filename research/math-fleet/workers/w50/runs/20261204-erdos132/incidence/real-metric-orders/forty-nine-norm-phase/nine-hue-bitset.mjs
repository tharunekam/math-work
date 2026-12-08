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
export function searchCapacities(mode,span,size,B,only=null,onHit=null){
 if(B.length!==7||B[1]!==1||B.slice(1).some(n=>!Number.isInteger(n)||n<1||n>7))throw Error("expected six nonempty banks and an anchored singleton norm one");
 const {table,bins,moved}=localGraph(mode),Q=49,H=[1,2,3,4,5,6],U=H.filter(h=>B[h]===1);
 const stats={mode,span,size,U,palettes:0,cores:0,nodes:0,passing:0,maxVertices:0},examples=[],good=new Uint8Array(49),degree=new Int16Array(2401),active=new Uint8Array(2401),queue=new Uint16Array(2401),vs=new Uint16Array(2401);
 let cap=0,W=0,A,alive,ordered,bounds,rest,avail,next;const chosen=[];let currentPalette;
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;};
 // Reuse the adjacency matrix and per-depth work vectors between palettes.
 function prepare(n){if(n<=cap)return;cap=Math.max(32,2**Math.ceil(Math.log2(n)));W=Math.ceil(cap/32);A=new Uint32Array(cap*W);alive=new Uint32Array(W);
  const make=ctor=>Array.from({length:size},()=>new ctor(W));rest=make(Uint32Array);avail=make(Uint32Array);next=make(Uint32Array);
  ordered=Array.from({length:size},()=>new Uint16Array(cap));bounds=Array.from({length:size},()=>new Uint16Array(cap));}
 // Each greedy color is independent, so its prefix bounds every extending clique.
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
 const rows=H.map(h=>{const r=[];function pick(v,i){if(v.length===B[h]){r.push(v);return;}for(let j=i;j<=7-(B[h]-v.length);j++)pick([...v,h+7*j],j+1);}pick([],0);return r;});
 const singles=H.filter(h=>B[h]===1&&h!==1),splits=H.filter(h=>B[h]>1);
 const canon=(P)=>{const raw=P.slice(1+singles.length).map(x=>(x/7)|0),key=raw.join('');
 for(let k=2;k<7;k++){let s=0,out=[];for(const h of splits){out.push(...raw.slice(s,s+B[h]).map(x=>k*x%7).sort((a,b)=>a-b));s+=B[h];}if(out.join('')<key)return false;}return true;};
 for(let p=span[0];p<span[1];p++){let t=p,sc=[],first=0;for(const h of singles){const x=t%7;t=t/7|0;sc.push(h+7*x);if(!first&&x)first=x;}if(mode==='tangent'&&first>1)continue;
 const prefix=[1,...sc];function visit(i){if(i===splits.length){if(mode!=='tangent'||first||canon(prefix))test(prefix.slice());return;}const h=splits[i];for(const xs of rows[h-1]){prefix.push(...xs);visit(i+1);prefix.length-=xs.length;}}visit(0);}
 return {stats,examples};
}
// The original three-singleton / three-binary API retains its enumeration order.
export function fastPalettes(mode,span,size,U,only=null,onHit=null){
 const B=[0,...[1,2,3,4,5,6].map(h=>U.includes(h)?1:2)];
 return searchCapacities(mode,span,size,B,only,onHit);
}

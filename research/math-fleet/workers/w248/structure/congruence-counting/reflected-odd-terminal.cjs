'use strict';
const {sparseShapes}=require('./verify-terminal-through-32.cjs');
function centered(K,cap,opts,even){
 if(K<1||(K%2===0)!==even)throw Error('wrong parity for center');
 const k=Math.floor(K/2)+1,g=sparseShapes(k),matrix=[],ids=new Map(),heights=[],inverses=[],rights=[],reflections=[],nearby=[],boundary=[],products=[];
 function put(a,b,c,d){if(a<0||!a&&(b<0||!b&&(c<0||!c&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   const h=Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d));
   const key=h<1024?(((a+1024)*2048+b+1024)*2048+c+1024)*2048+d+1024:[a,b,c,d].join(',');if(h>=33554432)throw Error('integer precision');
   const previous=ids.get(key);if(previous!==undefined)return previous;
   const id=matrix.length;ids.set(key,id);matrix.push([a,b,c,d]);heights.push(h);return id;}
 const I=put(1,0,0,1),S=put(0,-1,1,0),T=put(1,1,0,1),V=put(1,-1,0,1),letters=[S,T,V];
 function mul(i,j){const [a,b,c,d]=matrix[i],[e,f,g,h]=matrix[j];return put(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h);}
 function iv(i){const [a,b,c,d]=matrix[i];return inverses[i]??(inverses[i]=put(d,-b,-c,a));}
 function ref(i){if(reflections[i]!==undefined)return reflections[i];const [a,b,c,d]=matrix[i];return reflections[i]=put(a,-b,-c,d);}
 function prepend(i,j){const row=products[i]??(products[i]=[]);return row[j]??(row[j]=mul(i,j));}
 function nbh(i){return rights[i]??(rights[i]=[i,...letters.map(t=>mul(i,t))]);}
 const tr=i=>Math.abs(matrix[i][0]+matrix[i][3]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 let wave=[I],seen=new Set(wave),near=[I],far=[];
 for(let d=1;d<=3;d++){let next=[];for(const x of wave)for(const v of nbh(x))if(!seen.has(v)){seen.add(v);next.push(v);}
   wave=next;if(d<=2)near.push(...wave);else far=wave;}
 const nearAt=i=>nearby[i]??(nearby[i]=near.map(y=>mul(i,y)));
 const boundaryAt=i=>boundary[i]??(boundary[i]=far.map(y=>mul(i,y)));
 const cache=new Map();
 function* branch(state,k,c,sign,root=false){
   if(!k){yield [];return;}
   const [a,b,x,y]=g.states[state],key=[state,k,c,sign].join(',');
   if(!root&&k<=8&&cache.has(key)){yield* cache.get(key);return;}
   const t=sign===1?T:V,child0=mul(S,t),child1=mul(mul(child0,S),t),saved=[];
   for(const [q,l,i,z,r,j,w] of g.options(state,k,c)){
     const [C,,,F]=g.states[q.mask];if(root&&(x!==F||y!==C))continue;
     for(const A of branch(l,i,z,-sign))for(const B of branch(r,j,w,-sign)){
       let row=[];if(a)row.push(I);if(b)row.push(S);
       for(let h of A)row.push(prepend(child0,h));for(let h of B)row.push(prepend(child1,h));
       if(!root&&k<=8)saved.push(row);yield row;}}
   if(!root&&k<=8)cache.set(key,saved);
 }
 function emitShape(size,A){const row={size,A:A.map(i=>matrix[i])};if(opts.onShape)opts.onShape(row);else shapes.push(row);}
 const rows={},shapes=[],stats={maxTrace:0,maxEntry:0,gcdChecks:0,withBoth:0};
 function possible(v,N,Nset,H){if(Nset.has(v))return true;if(heights[v]+H<1025)return false;
   for(let y of N)for(let sign of [-1,1]){stats.gcdChecks++;let c=0;for(let j=0;j<4;j++){c=gcd(c,matrix[v][j]-sign*matrix[y][j]);if(c&&c<1025)break;}
     if(c===0||c>=1025)return true;}return false;}
 function screen(A,N,budget){
   const Nset=new Set(N),H=Math.max(...N.map(i=>heights[i])),candidates=new Set();
   for(let x of A.slice(0,budget+1))for(let y of N)candidates.add(mul(y,iv(x)));
   let us=[],ts=[];for(let h of candidates){let t=tr(h);stats.maxTrace=Math.max(stats.maxTrace,t);
     const u=t===0||t>=1025,v=h!==I&&(t===2||t+2>=1025);if(!u&&!v)continue;
     let exterior=0;for(let x of A){let z=mul(h,x);stats.maxEntry=Math.max(stats.maxEntry,heights[z]);if(!possible(z,N,Nset,H)&&++exterior>budget)break;}
     if(exterior<=budget){if(u)us.push(h);if(v)ts.push(h);}
   }
   if(us.length&&ts.length)stats.withBoth++;
   return [Number(!!us.length),Number(!!ts.length),Number(!!(us.length&&ts.length))];
 }
 if(even){
 const classes={fixed:{raw:0,connected:0,exposed:0},swapped:{raw:0,connected:0,exposed:0}};
 function test(A,expected,kind){
   A=[...new Set(A)];const N=[...new Set(A.flatMap(nbh))],size=N.length,cnt=classes[kind];cnt.raw++;
   if(A.length!==K||size!==expected)throw Error('geometry '+[K,kind,A.length,size,expected]);
   const select=new Set(A),reached=new Set([A[0]]),queue=[A[0]];
   for(let i=0;i<queue.length;i++)for(let v of nearAt(queue[i])){if(select.has(v)&&!reached.has(v)){queue.push(v);reached.add(v);}}
   if(reached.size!==K)return;cnt.connected++;
   const row=rows[size]??=(new Array(5).fill(0));row[0]++;
   const A2=new Set(A.flatMap(nearAt));
   if(!A.every(x=>boundaryAt(x).some(v=>!A2.has(v))))return;row[1]++;cnt.exposed++;
   if(opts.shapes){emitShape(size,A);return;}
   if(size>=2*K)return;
   const [u,t,b]=screen(A,N,2*K-1-size);row[2]+=u;row[3]+=t;row[4]+=b;
 }
 for(const a of [0,1])for(let x=0;x<2;x++)for(let y=0;y<2;y++){
   const state=12*a+2*x+y,h=a?2:x+y,m=K/2+a;
   if(opts.axis==='swapped'||opts.states&&!opts.states.includes(state))continue;
   for(let c=1;2*c-h<=cap;c++)if(2*c-h>=(opts.minCost||0))for(const half of branch(state,m,c,1,true))
     test([...half,...half.map(ref)],2*c-h,'fixed');
 }
 const flip=i=>prepend(S,ref(i)),p0=mul(S,T),p1=mul(S,V);
 function params(a,i,limit){
  let vals=[];
  for(let C of [0,1])for(let D of [0,1]){
    if(i===0&&(C||D))continue;
    const state=8*C+4*D+2*a+D;
    for(let cost=0;2*cost<=limit;cost++)if(g.count(state,i,cost))vals.push({C,D,cost,state});
  }return vals;
 }
 for(let a of [0,1])for(let i=0;i<=K/2-a;i++){
  if(opts.axis==='fixed'||opts.indices&&(i<opts.indices[0]||i>opts.indices[1]))continue;
  const j=K/2-a-i;
  for(const x of params(a,i,cap))for(const y of params(a,j,cap)){
    if(!a&&i&&j&&!(x.C&&y.C))continue;
    const h=a||x.C||y.C?2:0,cost=h+2*(x.cost+y.cost);if(cost>cap||cost<(opts.minCost||0))continue;
    for(const A of branch(x.state,i,x.cost,-1))for(const B of branch(y.state,j,y.cost,1)){
      const X=[...A.map(t=>prepend(p0,t)),...B.map(t=>prepend(p1,t))];
      test([...(a?[I,S]:[]),...X,...X.map(flip)],cost,'swapped');
    }
  }
 }
 return {K,cap,classes,rows,stats,...(opts.shapes?{shapes}:{})};

 }
 for(const state of [8,9,10,11])for(let c=1;2*c-2<=cap;c++){
   for(const h of branch(state,k,c,1,true)){
     const A=[...new Set([...h,...h.map(ref)])],N=[...new Set(A.flatMap(nbh))],size=N.length;
     if(A.length!==K||size!==2*c-2||!A.includes(I)||A.includes(S))throw Error('half geometry '+[K,state,c,A.length,size]);
     const row=rows[size]??=(new Array(5).fill(0));row[0]++;
     const A2=new Set(A.flatMap(nearAt));
     if(!A.every(x=>boundaryAt(x).some(v=>!A2.has(v))))continue;row[1]++;
     if(opts.shapes){emitShape(size,A);continue;}
     if(size>=2*K)continue;
     const [u,t,b]=screen(A,N,2*K-1-size);row[2]+=u;row[3]+=t;row[4]+=b;
   }
 }
 return {K,cap,rows,stats,...(opts.shapes?{shapes}:{})};
}
function reflected(K,cap=2*K-1,opts={}){return centered(K,cap,opts,false);}
function evenReflected(K,cap=2*K-1,opts={}){return centered(K,cap,opts,true);}
if(require.main===module)console.log(JSON.stringify((Number(process.argv[2])%2?reflected:evenReflected)(Number(process.argv[2]))));
module.exports={reflected,evenReflected};

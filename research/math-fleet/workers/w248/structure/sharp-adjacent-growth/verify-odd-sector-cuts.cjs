const read=p=>JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,p),'utf8'));
const {model,matmul,S,Si,T}=require('./signed-transport-arithmetic.cjs');
function maxFlow(n,source,sink,arcs){
 const adj=Array.from({length:n},()=>[]);for(const [i,j,c] of arcs){
   const a={to:j,cap:c,rev:adj[j].length},b={to:i,cap:0,rev:adj[i].length};adj[i].push(a);adj[j].push(b);}
 let total=0,level;
 for(;;){level=Array(n).fill(-1);level[source]=0;const q=[source];
  for(let z=0;z<q.length;z++)for(const a of adj[q[z]])if(a.cap>0&&level[a.to]<0){level[a.to]=level[q[z]]+1;q.push(a.to);}
  if(level[sink]<0)break;const ptr=Array(n).fill(0);
  function dfs(v,f){if(v===sink)return f;
   for(;ptr[v]<adj[v].length;ptr[v]++){const a=adj[v][ptr[v]];if(a.cap>0&&level[a.to]===level[v]+1){
    const z=dfs(a.to,Math.min(f,a.cap));if(z){a.cap-=z;adj[a.to][a.rev].cap+=z;return z;}}}return 0;}
  let z;while((z=dfs(source,Number.MAX_SAFE_INTEGER)))total+=z;
 }
 return {total,cut:level.map(v=>v>=0)};
}
function secflow(n,capture=false,far=true,capTwo=false){
 const g=model(n,'p',true),mod=x=>(x%n+n)%n,key=m=>g.key(m.map(mod)),groups=[];
 for(const {m,w} of g.queue)if(g.seen.get(key(matmul(Si,m))).length===w.length+1)(groups[w.length]||=[]).push(m);
 const F=[0,1];while(F.length<=groups.length+2)F.push(F.at(-1)+F.at(-2));
 let res=[];
 for(let d=3;d<groups.length;d++){
  const X=groups[d],Y=groups[d-1],src=X.length+Y.length,sink=src+1,idx=new Map(Y.map((y,i)=>[key(y),i])),a=capTwo?1:F[d],b=capTwo?2:F[d+1],M=a*X.length+1;
  let arcs=[],ysets=[];
  for(let i=0;i<X.length;i++){let x=X[i],s=new Set;
   for(const j of [S,Si,T(1),T(-1)]){
    const neighbors=[matmul(j,x),matmul(x,j)];if(far)neighbors.push(matmul(matmul(matmul(S,j),Si),x));
    for(const v of neighbors){let k=idx.get(key(v));if(k!==undefined)s.add(k);}
   }
   arcs.push([src,i,a]);for(const j of s)arcs.push([i,X.length+j,M]);ysets.push(s);
  }
  for(let j=0;j<Y.length;j++)arcs.push([X.length+j,sink,b]);
  const f=maxFlow(sink+1,src,sink,arcs);
  if(f.total<a*X.length){let left=X.map((x,i)=>f.cut[i]?i:-1).filter(i=>i>=0),right=[...new Set(left.flatMap(i=>[...ysets[i]]))];
    if(a*left.length<=b*right.length)throw Error('no cut');
    res.push({d,left:left.length,right:right.length,...(capture?{X:left.map(i=>X[i]),Y:right.map(i=>Y[i])}:{})});}
 }return [n,Math.max(0,groups.length-3),res];
}
const facts=read('odd-sector-cuts.json');
function verify(n,d,X,expected){
 const g=model(n,'p',true),mod=x=>(x%n+n)%n,key=x=>g.key(x.map(mod)),dist=x=>g.seen.get(key(x)).length;
 const parents=new Set(),all=new Set(X.map(key));if(all.size!==X.length)throw Error('duplicated child');
 for(const x of X){if(dist(x)!==d||dist(matmul(Si,x))!==d+1)throw Error('not a strict child');
  for(const j of [S,Si,T(1),T(-1)])for(const y of [matmul(x,j),matmul(j,x),matmul(matmul(matmul(S,j),Si),x)])
   if(dist(y)===d-1&&dist(matmul(Si,y))===d)parents.add(key(y));
 }
 if(parents.size!==expected.length||!expected.every(y=>parents.has(key(y))))throw Error('neighborhood mismatch');
 let A=-1,B=-1;for(let j=0;j<=Math.floor(n/2);j++){const x=dist(T(j)),y=dist(T(j).map(t=>-t));if(y>x)B=j;if(y===x+2)A=j;}
 return [n,d,X.length,parents.size,A,B];
}
for(const w of facts)console.log(JSON.stringify(verify(w.n,w.d,w.X,w.Y)));
for(let n=3;n<19;n+=2)if(secflow(n)[2].length)throw Error('earlier Fibonacci counterexample '+n);
for(let n=3;n<51;n+=2)if(secflow(n,false,true,true)[2].length)throw Error('earlier capacity-two counterexample '+n);
console.log('All smaller odd moduli saturate the asserted comparison; even levels follow from the universal theorem.');

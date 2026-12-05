'use strict';
const {I,S,Si,T,matmul}=require('./signed-transport-arithmetic.cjs');
function fourthData(n=0){
 const norm=x=>n?x.map(v=>(v%n+n)%n):x,key=x=>norm(x).join(','),seen=new Set([key(I)]),levels=[[I]],moves=[S,Si,T(1),T(-1)];for(let d=1;d<=4;d++){let v=[];for(let x of levels[d-1])for(let j of moves){let y=norm(matmul(x,j)),z=key(y);if(!seen.has(z)){seen.add(z);v.push(y);}}levels.push(v);}
 let X=levels[4],Y=levels[3],idx=new Map(Y.map((y,j)=>[key(y),j])),R=[],F=[];
 for(let i=0;i<X.length;i++){let x=X[i],ns=new Set;for(let j of moves)for(let v of [matmul(x,j),matmul(j,x)])if(idx.has(key(v)))ns.add(idx.get(key(v)));for(let z of ns)R.push([i,z]);
  for(let j of [T(-1),T(1)]){let y=matmul(matmul(matmul(S,j),Si),x),z=idx.get(key(y));if(z!==undefined&&!ns.has(z)&&!F.some(([ii,jj])=>ii===i&&jj===z))F.push([i,z]);}
 }return {X,Y,R,F};
}function maxFlow(n,source,sink,arcs){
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
function optimizeFourth(n){
 const {X,Y,R,F}=fourthData(n),src=X.length+Y.length,sink=src+1,base=R.map(([i,j])=>[i,X.length+j,200]);X.forEach((_,i)=>base.push([src,i,5]));Y.forEach((_,j)=>base.push([X.length+j,sink,8]));
 const solve=mask=>maxFlow(sink+1,src,sink,base.concat(F.filter((_,j)=>mask&(1n<<BigInt(j))).map(([i,j])=>[i,X.length+j,200])));
 let solutions;
 for(let limit=0;limit<=F.length;limit++){solutions=new Set();const visit=new Set();
  function search(mask,d){if(visit.has(mask))return;visit.add(mask);let o=solve(mask);if(o.total===5*X.length){solutions.add(mask);return;}if(d>=limit)return;
  F.forEach(([i,j],k)=>{let v=1n<<BigInt(k);if(!(mask&v)&&o.cut[i]&&!o.cut[X.length+j])search(mask|v,d+1);});}
  search(0n,0);if(solutions.size){const first=[...solutions][0];
   return {n,children:X.length,parents:Y.length,available:F.length,necessary:limit,number:solutions.size,edges:F.filter((_,i)=>first&(1n<<BigInt(i))).map(([i,j])=>[X[i],Y[j]])};}
 }throw Error('no feasible subset');
}
const wanted=JSON.parse(require('node:fs').readFileSync(require('node:path').join(__dirname,'radius-four-supplements.json'),'utf8'));
for(const r of wanted){const z=optimizeFourth(r.n);if(JSON.stringify(z)!==JSON.stringify(r))throw Error('radius four certificate mismatch '+r.n);console.log(JSON.stringify(z));}

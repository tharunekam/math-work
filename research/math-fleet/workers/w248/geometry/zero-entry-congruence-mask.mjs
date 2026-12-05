function zeroMatch(n){const md=x=>(x%n+n)%n,key=v=>{v=v.map(md);let m=v.map(x=>md(-x));let a=v.join(','),b=m.join(',');return a<b?a:b},mat=new Map();const add=x=>mat.set(key(x),x.map(md));for(let u=1;u<n;u++){let v=1;while(v<n&&u*v%n!==1)++v;if(v===n)continue;for(let b=0;b<n;b++){add([u,b,0,v]);add([u,0,b,v]);add([0,u,-v,b]);add([b,u,-v,0]);}}
const pts=[...mat.values()],idx=new Map();const index=x=>{let q=key(x);if(!idx.has(q))idx.set(q,idx.size);return idx.get(q)};
const neighbors=pts.map(([a,b,c,d])=>[...new Set([[a,b,c,d],[b,-a,d,-c],[-c,-d,a,b],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]].map(index))]);
const N=2*pts.length;let pa=new Int32Array(N).fill(-1),pb=new Int32Array(idx.size).fill(-1),dist=new Int32Array(N),queue=new Int32Array(N);
function dfs(x){for(const y of neighbors[x>>1])if(pb[y]<0||(dist[pb[y]]===dist[x]+1&&dfs(pb[y]))){pa[x]=y;pb[y]=x;return true;}dist[x]=-1;return false;}
let matched=0;
while(true){dist.fill(-1);let l=0,h=0;for(let i=0;i<N;i++)if(pa[i]<0){dist[i]=0;queue[h++]=i}let reach=false;while(l<h){let x=queue[l++];for(const y of neighbors[x>>1])if(pb[y]<0)reach=true;else if(dist[pb[y]]<0){dist[pb[y]]=dist[x]+1;queue[h++]=pb[y];}}
if(!reach)break;let got=0;for(let i=0;i<N;i++)if(pa[i]<0&&dfs(i))got++;if(!got)throw Error('augment');matched+=got;}
let deficient=[];if(matched<N){let seen=new Set(),qs=[];for(let i=0;i<N;i++)if(pa[i]<0){seen.add(i);qs.push(i)}for(let j=0;j<qs.length;j++){let i=qs[j];for(let y of neighbors[i>>1])if(pb[y]>=0&&!seen.has(pb[y])){seen.add(pb[y]);qs.push(pb[y])}}deficient=[...new Set(qs.map(x=>x>>1))];let reach=new Set(deficient.flatMap(i=>neighbors[i]));if(reach.size>=2*deficient.length)throw Error('Hall extraction');return {n,z:pts.length,target:idx.size,matched,unmatched:N-matched,def:missing(pts,deficient,reach,neighbors)};}
const used=new Set(),assignment=[];
for(let x=0;x<N;x++){const y=pa[x];if(y<0||used.has(y)||!neighbors[x>>1].includes(y))throw Error("invalid matching");used.add(y);
const [a,b,c,d]=pts[x>>1],operations=[[a,b,c,d],[b,-a,d,-c],[-c,-d,a,b],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]];
const op=operations.findIndex(k=>idx.get(key(k))===y);if(op<0)throw Error("absent group operation");assignment.push(op);}
return {n,z:pts.length,target:idx.size,matched,unmatched:0,operationDigits:assignment.join("")};function missing(p,d,v,nbr){return {left:d.length,closed:v.size,sample:d.slice(0,4).map(i=>p[i])}}}
const extremizer=[[1,-1,0,1],[1,0,-1,1],[0,1,-1,-1],[1,-1,1,0],[0,1,-1,1],[0,1,-1,0],[1,0,0,1],[1,-2,0,1],[1,1,-1,0],[1,1,0,1],[2,1,-1,0],[1,0,1,1],[1,2,0,1],[0,1,-1,2],[1,-3,0,1],[2,-1,1,0],[0,1,-1,-2],[1,3,0,1]];
function extremalCheck(n=0){const key=v=>{let x=v.map(z=>n?(z%n+n)%n:z),a=x.join(","),b=x.map(z=>n?(n-z)%n:-z).join(",");return a<b?a:b};const outputs=new Set();for(const [a,b,c,d] of extremizer)for(const y of [[a,b,c,d],[b,-a,d,-c],[-c,-d,a,b],[a,a+b,c,c+d],[a,b-a,c,d-c],[a+c,b+d,c,d],[a-c,b-d,c,d]])outputs.add(key(y));return {inputs:new Set(extremizer.map(key)).size,closedNeighbors:outputs.size};}
const largest=Number(process.argv[2]??99),rows=[];let first=null;
for(let n=3;n<=largest;n+=2){const r=zeroMatch(n);if(n===11)first=r.operationDigits;delete r.operationDigits;if(n>=9){let sharp=extremalCheck(n);if(sharp.inputs!==18||sharp.closedNeighbors!==36)throw Error("sharp input");}rows.push(r);}
console.log(JSON.stringify({largest,rows,operationsAtEleven:first,integralExtremizer:extremizer,integralCount:extremalCheck()},null,2));

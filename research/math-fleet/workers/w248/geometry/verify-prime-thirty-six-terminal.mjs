// Reconstruct every unresolved connected lift for the prime F<=36 theorem.
// key encodes integer coordinates in [-27,27]. Radius-two connectivity
// is used only for potential extensions and the final component check.
const enumerate = function(limit){const key=(x,y)=>(x+36)*80+y+36,un=z=>[(z/80|0)-36,z%80-36],orb=(x,y)=>[...new Set([key(x,y),key(-x,-y),key(y,x),key(-y,-x)])],DS=[0,1,-1,80,-80],near=[];for(let i=-2;i<=2;i++)for(let j=-2;j<=2;j++)if(0<Math.abs(i)+Math.abs(j)&&Math.abs(i)+Math.abs(j)<=2)near.push(80*i+j);const check=new Set,sh=[],stats={rowsets:0,steps:0,final:0};function rec(X,k,q){const e=X.size-q;const N=new Set;for(const z of X)for(const v of DS)N.add(z+v);if(X.size>k||N.size+e>=limit||N.size>(k===13?29:29))return;const rep=k+":"+[...X].sort((a,b)=>a-b).join();if(check.has(rep))return;check.add(rep);stats.steps++;if(X.size===k){const a=[...X].map(un),V=new Set([[...X][0]]),Q=[...V];for(let u=0;u<Q.length;u++)for(const j of near){const w=Q[u]+j;if(!V.has(w)&&X.has(w)){V.add(w);Q.push(w)}}if(V.size!==X.size)return;stats.final++;sh.push({a,N:N.size,q,k});return}const cand=new Set;for(const z of X)for(const v of near)if(!X.has(z+v))cand.add(z+v);for(const z of cand){const [a,b]=un(z);if(Math.abs(a)>27||Math.abs(b)>27||Math.abs(a)===1||Math.abs(b)===1||(!a&&!b))continue;const O=orb(a,b);if(X.size+O.length<=k)rec(new Set([...X,...O]),k,q)}}
for(const k of [13,14])for(const q of [6,8]){function rs(pos,Y){if(Y.length===q/2){stats.rowsets++;const X=new Set;for(const y of Y)for(const z of orb(1,y))X.add(z);if(k===13)X.add(key(0,0));else if(X.has(key(0,0)))return;rec(X,k,q);return}for(let t=pos;t<=27;t++)rs(t+1,[...Y,t])}rs(-27,[])}return {stats,sh}};
const closedBilateral = function(a,t){const N=new Set;function add(z){for(const s of [-1,1])N.add(z.map(i=>s*i).join(","))}for(const [x,y]of a){const A=2*x,B=2*x*y-t,C=2,D=2*y;add([A,B,C,D]);for(const j of [-1,1]){add([A+j*C,B+j*D,C,D]);add([A,B+j*A,C,D+j*C]);add([-j*C,-j*D,j*A,j*B]);add([j*B,-j*A,j*D,-j*C])}}return N.size};
function smallPrime(n){const m=x=>(x%n+n)%n,rad=n*n*n*n;const enc=(a,b,c,d)=>((a*n+b)*n+c)*n+d,src=enc(1,0,0,1),dist=new Int16Array(rad).fill(-1),Q=[src];dist[src]=0;for(let head=0;head<Q.length;head++){const id=Q[head];let j=id,d=j%n;j=(j-d)/n;let c=j%n;j=(j-c)/n;let b=j%n,a=(j-b)/n;for(const y of [enc(a,m(b+a),c,m(d+c)),enc(a,m(b-a),c,m(d-c)),enc(b,m(-a),d,m(-c)),enc(m(-b),a,m(-d),c)])if(dist[y]===-1){dist[y]=dist[id]+1;Q.push(y);}}

  const hist=[];for(const k of Q)hist[dist[k]]=(hist[dist[k]]||0)+1;if(hist.at(-1)>hist.at(-2))throw Error('terminal rise '+n);return [n,hist.at(-2),hist.at(-1)];}

const {stats,sh}=enumerate(36);
if(stats.rowsets!==734580||sh.length!==5)throw Error('shape census');
const report=sh.map(({a,k,q,N})=>{
  if(a.some(([x,y])=>Math.max(Math.abs(x),Math.abs(y))>2))throw Error('coefficient range');
  const hasAxis=a.some(([x,y])=>!x||!y);
  const parameters=Array.from({length:49},(_,i)=>i-24).filter(t=>t!==0&&(!hasAxis||Math.abs(t)!==2)).concat(100);
  const min=Math.min(...parameters.map(t=>closedBilateral(a,t)));
  if(min<72)throw Error('small marked neighborhood');
  return {k,q,grid:N,minimum_full_closed:min,coordinates:a};
});
const small=[5,7,11,13,17,19,23,29,31,37,41,43,47,53].map(smallPrime);
console.log(JSON.stringify({stats,report,small_prime_original_walks:small}));

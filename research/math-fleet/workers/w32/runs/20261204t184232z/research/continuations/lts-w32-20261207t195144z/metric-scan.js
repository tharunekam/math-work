// Exact finite masks in integer diagonal metrics; no global optimization claim.
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function divisors(n){let s=[];for(let d=1;d<=n;d++)if(n%d===0)s.push(d);return s}
function productHist(I,J){const h=new Map();for(let i=1;i<=I;i++)for(let j=1;j<=J;j++){let k=i*j;h.set(k,(h.get(k)||0)+1)}return h}
const cache=new Map();
function allocationBound(A,B,M,R){
 const key=[A,B,M,R].join(",");if(cache.has(key))return cache.get(key);
 let sum=0;
 for(const b of divisors(B))for(const a of divisors(A)){
  const f=productHist(Math.floor(M/b),Math.floor(2*M/(B/b)));
  const g=productHist(Math.floor(R/a),Math.floor(2*R/(A/a)));
  for(const [v,m] of f)sum+=m*(g.get(v)||0);
 }
 cache.set(key,sum);return sum;
}
function color(x,y,mode){
 const mod=v=>((v%2)+2)%2;
 if(mode===0)return mod(x+y);if(mode===1)return mod(x);if(mode===2)return mod(y);
 if(mod(x+y)!==0)return -1;
 if(mode===3)return mod(x);if(mode===4)return mod((x+y)/2);
 return mod((x-y)/2);
}
function mask(n,A,B,mode,sx,sy){
 const h=Math.ceil(2*Math.sqrt(n))+4,L=[],R=[];
 for(let x=-h;x<=h;x++)for(let y=-h;y<=h;y++){
  const c=color(x,y,mode);if(c===-1)continue;
  (c?R:L).push([x,y,A*sx*x*x+B*sy*y*y]);
 }
 const cmp=(u,v)=>u[2]-v[2]||u[0]-v[0]||u[1]-v[1];
 L.sort(cmp);R.sort(cmp);
 if(L.length<n||R.length<n)throw Error("insufficient points");
 return [L.slice(0,n).map(p=>p.slice(0,2)),R.slice(0,n).map(p=>p.slice(0,2))];
}
function evaluate(A,B,L,R){
 const S=new Set(),direct=new Set();let M=0,H=0;
 for(const [x,y] of L)for(const [u,v] of R){
  const a=Math.abs(x-u),c=Math.abs(y-v);M=Math.max(M,a);H=Math.max(H,c);
  S.add(a+","+c);direct.add(A*a*a+B*c*c);
 }
 const hist=new Map();for(const s of S){const [a,c]=s.split(",").map(Number),k=A*a*a+B*c*c;hist.set(k,(hist.get(k)||0)+1)}
 let E=0;for(const f of hist.values())E+=f*f;
 const W=S.size,K=hist.size,upper=W+2*allocationBound(A,B,M,H);
 if(K!==direct.size||W*W>K*E||E>upper)throw Error("energy/direct mismatch");
 const analytic=W+4*M*H*divisors(A).length*divisors(B).length/Math.sqrt(A*B)*(1+2*Math.log(Math.max(1,2*M,2*H)));
 if(upper>analytic+1e-7)throw Error("allocation exceeds analytic bound");
 if((A>H*H||B>M*M)&&K!==W)throw Error("large coefficient collision");
 return {K,W,E,upper,M,R:H};
}
function scan(){
 const metrics=[[1,1],[2,1],[3,1],[5,1],[6,1],[7,1],[10,1],[11,1],[13,1],[15,1],[17,1],[19,1],[23,1],[29,1],[31,1],[41,1],[65,1],[101,1],[257,1],[1025,1],[4097,1],[2,3],[3,5],[5,7],[7,11],[11,13],[13,17],[17,19],[31,37],[97,101]];
 const sizes=[16,32,64,128,256],scales=[[1,1],[1,4],[4,1]],rows=[];let configs=0,pairs=0,strict=0,injective=0,maxRatio=0;
 for(const n of sizes)for(const [A,B] of metrics){
  if(gcd(A,B)!==1)throw Error("noncoprime metric");let best=null;
  for(let mode=0;mode<6;mode++)for(const [sx,sy] of scales){
   const [L,R]=mask(n,A,B,mode,sx,sy),v=evaluate(A,B,L,R);
   configs++;pairs+=n*n;if(v.K===v.W)injective++;if(v.upper>v.E)strict++;
   maxRatio=Math.max(maxRatio,(v.E-v.W)/Math.max(1,v.upper-v.W));
   const record={n,A,B,mode,sx,sy,...v};
   if(best===null||v.K<best.K)best=record;
  }
  rows.push(best);
 }
 return {configs,pairs,strict,injective,maxRatio,allocationScopes:cache.size,rows};
}
console.log(JSON.stringify(scan(),null,2));

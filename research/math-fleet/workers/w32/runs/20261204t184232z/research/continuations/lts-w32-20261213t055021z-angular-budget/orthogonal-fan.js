// Exact BigInt experiment. Run with node orthogonal-fan.js.
function experiment(){
const assert=(b,msg)=>{if(!b)throw Error(msg)};
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],norm=a=>a[0]*a[0]+a[1]*a[1],conj=a=>[a[0],-a[1]],key=a=>a.join(",");
const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
const cases=[
 {pool:[[5,2],[6,1],[5,4]],h:2,w:2,f:1},
 {pool:[[5,2],[6,1],[10,1],[14,1],[20,1]],h:2,w:2,f:2},
 {pool:[[10,1],[14,1],[16,1],[20,1],[28,15]],h:3,w:2,f:2},
 {pool:[[5,2],[6,1],[5,4],[10,1],[14,1],[20,1],[28,15]],h:2,w:2,f:3}
];
const pop=x=>{let n=0;while(x){n+=x&1;x>>=1}return n};
const inc=(m,k,v=1)=>m.set(k,(m.get(k)||0)+v);
const choose2=n=>n*(n-1)/2;
function dir(a,b){let [x,y]=sub(b,a),g=gcd(x,y);x/=g;y/=g;if(x<0n||(x===0n&&y<0n)){x=-x;y=-y}return [x,y]}
function directionCounts(A){let out=new Map();for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)inc(out,key(dir(A[i],A[j])));return out}
function orthKey(s){let [x,y]=s.split(",").map(BigInt);let a=-y,b=x;if(a<0n||(a===0n&&b<0n)){a=-a;b=-b}return key([a,b])}
function statistics(A,B){
 const n=A.length;assert(n===B.length&&new Set([...A,...B].map(key)).size===2*n,"disjoint");
 let labels=new Set(),G=0n, maxR2=0n, maxL=0n, sides=[];
 for(const a of [...A,...B])if(norm(a)>maxR2)maxR2=norm(a);
 for(const [C,D] of [[A,B],[B,A]]){
  let multiplicity=new Map(),E=0,maxFiber=0,minPin=n;
  for(const a of C){
   let F=new Map();
   for(let j=0;j<n;j++){
    let L=norm(sub(a,D[j]));labels.add(L.toString());G=gcd(G,L);if(L>maxL)maxL=L;
    let k=L.toString();if(!F.has(k))F.set(k,[]);F.get(k).push(j)
   }
   minPin=Math.min(minPin,F.size);
   for(const q of F.values()){
    maxFiber=Math.max(maxFiber,q.length);E+=choose2(q.length);
    for(let j=0;j<q.length;j++)for(let k=j+1;k<q.length;k++)inc(multiplicity,q[j]+","+q[k]);
   }
  }
  let T=0,maxPins=0;for(let v of multiplicity.values()){T+=choose2(v);maxPins=Math.max(maxPins,v)}
  assert(n*n*n<=labels.size*(n*n+2*E),"Cauchy");
  assert(E*E<=choose2(n)*(E+2*T),"second moment");
  sides.push({E,T,maxFiber,maxPins,minPin});
 }
 let DA=directionCounts(A),DB=directionCounts(B),S=0;
 for(const [d,v] of DB) S+=v*(DA.get(orthKey(d))||0);
 assert(sides.every(s=>s.T<=S),"direction majorant");
 return {n,K:labels.size,G:String(G),R2:String(maxR2),maxL:String(maxL),S,distinctDirections:[DA.size,DB.size],sides}
}
function diskControl(n){
 let s=Math.ceil(Math.sqrt(2*n))+2,groups=[[],[]];
 for(let x=-s;x<=s;x++)for(let y=-s;y<=s;y++)groups[((x+y)%2+2)%2].push([BigInt(x),BigInt(y)]);
 for(let v of groups)v.sort((a,b)=>Number(norm(a)-norm(b))||Number(a[0]-b[0])||Number(a[1]-b[1]));
 return statistics(groups[0].slice(0,n),groups[1].slice(0,n))
}
let output=[];
for(const c of cases){
 let pool=c.pool.map(x=>x.map(BigInt)),p=pool.map(norm),P=p.reduce((a,b)=>a*b,1n),k=p.length;
 for(let v of p){for(let j=2n;j*j<=v;j++)assert(v%j!==0n,"prime")}
 assert(new Set(p.map(String)).size===p.length,"distinct");
 let g0=pool.reduce(mul,[1n,0n]),A=[],tags=[];
 for(let mask=0;mask<(1<<k);mask++)if(pop(mask)<=c.f){
  let g=pool.reduce((a,b,i)=>mul(a,(mask>>i)&1?conj(b):b),[1n,0n]);
  for(let x=1;x<=c.h;x++)for(let y=0;y<c.w;y++){
   A.push(mul(g,[2n*BigInt(x),2n*BigInt(y)]));tags.push(mask);
  }
 }
 let r2=c.h*c.h+(c.w-1)**2;assert(p.every(x=>x>4n*BigInt(r2)),"small multiplier");
 let records=[];
 for(let rot of [0,1])for(let shift=0;shift<4;shift++){
  let t=mul(g0,units[shift]),B=A.map(a=>add(mul(a,units[rot]),t));
  let s=statistics(A,B);let covered=0,edgeChecks=0,canonicalLabels=new Set();
  for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
   let L=norm(sub(A[i],B[j])),common=0;
   for(let l=0;l<k;l++)if(!((tags[i]|tags[j])&(1<<l))){assert(L%p[l]===0n,"guaranteed coverage");common++}
   assert(common>=k-2*c.f,"majority");covered+=common;edgeChecks++;
   if(i===0&&rot===1){
    for(let l=0;l<k;l++)assert((L%p[l]===0n)===!(tags[j]&(1<<l)),"exact canonical profile");
    canonicalLabels.add(String(L))
   }
  }
  assert(BigInt(s.R2)<P*P,"subperiod");
  if(rot===1){assert(s.G==="1","primitive");assert(canonicalLabels.size>=A.length-c.h*c.w+1,"canonical lower bound")}
  records.push({rotation:rot,shift,covered,edgeChecks,canonicalK:rot===1?canonicalLabels.size:null,...s})
 }
 output.push({pool:c.pool,primes:p.map(String),period:String(P),h:c.h,w:c.w,f:c.f,records,grid:diskControl(A.length)})
}
return output;
}
console.log(JSON.stringify(experiment(),null,2));

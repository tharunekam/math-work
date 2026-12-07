// Exact integer arithmetic for CRT; bounded safe integers for compact scan.
const templates=[
 {name:"axis-circle",U:[[1,0],[0,1]],V:[[-1,0],[0,-1]]},
 {name:"triangle-two-shell",U:[[0,0],[1,0],[0,1]],V:[[2,0],[0,2],[2,2]]},
 {name:"radius-five",U:[[3,4],[4,-3],[-3,-4],[-4,3]],V:[[4,3],[3,-4],[-4,-3],[-3,4]]},
 {name:"two-shell-six",U:[[1,0],[0,1],[-1,0],[0,-1],[2,1],[-2,-1]],V:[[1,1],[1,-1],[-1,1],[-1,-1],[1,-2],[-1,2]]}
];
function diffs(T){let M=new Map();for(let [a,b] of T.U)for(let [c,d] of T.V)M.set([a-c,b-d].join(","),[a-c,b-d]);return [...M.values()];}
function labels(T,r){return diffs(T).flatMap(([a,b])=>Array.from({length:2*r-1},(_,j)=>[a,b,j-r+1]));}
function generic(L){return new Set(L.map(([a,b,t])=>[a*a+b*b,2*t*b,2*t*a,t*t].join(","))).size;}
function horizontal(T,x,y){let a=[...T.U,...T.V].map(([u,v])=>typeof x==="bigint"?x*BigInt(u)-y*BigInt(v):x*u-y*v);return new Set(a).size===a.length;}
function compact(T,r){
 const L=labels(T,r), G=generic(L), n=T.U.length*r;
 let best=Infinity, win=null, tested=0, lowerGeneric=0, all=0;
 function gcd(a,b){return b?gcd(b,a%b):Math.abs(a);}
 for(let q=1;q<=4;q++)for(let x=-10;x<=10;x++)for(let y=-10;y<=10;y++){
  if(gcd(gcd(x,y),q)!==1||!horizontal(T,x,y))continue;
  tested++;const S=new Set(L.map(([a,b,t])=>(x*a-y*b)**2+(x*b+y*a+q*t)**2));
  if(S.size<G)lowerGeneric++;
  if(S.size<best){best=S.size;win=[x,y,q];}
 }
 const [x,y,q]=win;
 const coords=C=>C.flatMap(([a,b])=>Array.from({length:r},(_,j)=>[x*a-y*b,x*b+y*a+q*j]));
 const A=coords(T.U),B=coords(T.V);
 if(new Set([...A,...B].map(p=>p.join(","))).size!==2*n)throw Error("overlap");
 const S=new Set();for(let a of A)for(let b of B){all++;S.add((a[0]-b[0])**2+(a[1]-b[1])**2);}
 if(S.size!==best)throw Error("label recount");
 return {template:T.name,r,n,generic:G,best,win,tested,belowGeneric:lowerGeneric,witnessPairs:all};
}
const abs=x=>x<0n?-x:x;
const mod=(x,m)=>(x%m+m)%m;
function eg(a,b){let x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y];}return [a,x];}
function inv(a,m){let [g,x]=eg(mod(a,m),m);if(g!==1n)throw Error("inverse");return mod(x,m);}
function pow(a,k,m){let x=1n;while(k){if(k&1n)x=x*a%m;a=a*a%m;k>>=1n;}return x;}
function root(p){for(let a=2n;a<p;a++)if(pow(a,(p-1n)/2n,p)===p-1n)return pow(a,(p-1n)/4n,p);throw Error("root");}
const primes=(()=>{let A=new Uint8Array(1000001);let R=[];for(let i=2;i<A.length;i++)if(!A[i]){if(i%4===1)R.push(i);if(i*i<A.length)for(let j=i*i;j<A.length;j+=i)A[j]=1;}return R;})();
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1], det=(a,b)=>a[0]*b[1]-a[1]*b[0], sub=(a,b,q)=>[a[0]-q*b[0],a[1]-q*b[1]];
function round(a,b){if(b<0n){a=-a;b=-b;}return a<0n?-round(-a,b):(2n*a+b)/(2n*b);}
function reduce(a,b){while(true){if(dot(a,a)>dot(b,b))[a,b]=[b,a];let q=round(dot(a,b),dot(a,a));if(q===0n)return [a,b];b=sub(b,a,q);}}
function crtexp(T,r,B){
 const L=labels(T,r), target=generic(L);
 let P=1n,S=0n,H=0n;const blocks=[];
 for(let j=0;j<B;j++){
  const lo=[5000,50000,500000][j], hi=2*lo;
  let pp=primes.filter(p=>p>=lo&&p<=hi&&diffs(T).every(([a,b])=>(a*a+b*b)%p!==0)).slice(0,L.length+6);
  if(pp.length<L.length)throw Error("not enough primes");
  blocks.push(pp.map((p,i)=>{let [a,b,t]=L[i%L.length].map(BigInt),p0=BigInt(p),s=root(p0),h=mod(-s*t*inv(a+s*b,p0),p0);
   let I=inv(P,p0);S+=P*mod((s-S)*I,p0);H+=P*mod((h-H)*I,p0);P*=p0;
   return {p:p0,s,h,label:i%L.length};
  }));
 }
 const [a,b]=reduce([P,0n],[-S,1n]);
 if(abs(det(a,b))!==P||dot(a,a)!==P||dot(b,b)!==P||dot(a,b)!==0n)throw Error("not square");
 let base=[H,0n];const d=det(a,b);let c1=round(det(base,b),d),c2=round(det(a,base),d);
 base=sub(sub(base,a,c1),b,c2);
 let z=null, attempts=0;
 outer:for(let i=-8n;i<=8n;i++)for(let j=-8n;j<=8n;j++){
  const v=sub(sub(base,a,i),b,j);attempts++;
  if(!horizontal(T,...v))continue;
  let [x,y]=v;const values=L.map(([aa,bb,tt])=>{let a=BigInt(aa),b=BigInt(bb),t=BigInt(tt);return (a*x-b*y)**2n+(b*x+a*y+t)**2n;});
  if(new Set(values).size===target){z=v;break outer;}
 }
 if(z===null)throw Error("no generic point in tested shifts");
 const [x,y]=z;
 let checks=0;
 for(let block of blocks)for(let {p,s,h,label} of block){let [a,b,t]=L[label].map(BigInt);if(mod(x+s*y-h,p)!==0n||mod((a*x-b*y)**2n+(b*x+a*y+t)**2n,p)!==0n)throw Error("prime assignment");checks++;}
 const coords=C=>C.flatMap(([a,b])=>Array.from({length:r},(_,j)=>[BigInt(a)*x-BigInt(b)*y,BigInt(a)*y+BigInt(b)*x+BigInt(j),a,b,j]));
 const A=coords(T.U),V=coords(T.V),n=A.length;let M=new Map(),pairs=0,pairBlocks=0,G=0n,height=0n;
 for(let p of [...A,...V])for(let c of p.slice(0,2))if(abs(c)>height)height=abs(c);
 if(new Set([...A,...V].map(p=>p.slice(0,2).join(","))).size!==2*n)throw Error("overlap");
 const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return abs(x);};
 const lookup=new Map(L.map((l,i)=>[l.join(","),i]));
 for(let p of A)for(let q of V){
  const v=(p[0]-q[0])**2n+(p[1]-q[1])**2n;
  if(v===0n)throw Error("zero");G=gcd(G,v);M.set(v,(M.get(v)||0)+1);pairs++;
  let label=lookup.get([p[2]-q[2],p[3]-q[3],p[4]-q[4]].join(","));
  for(let block of blocks){if(v%block[label].p!==0n)throw Error("pair block");pairBlocks++;}
 }
 if(G!==1n||M.size!==target)throw Error("palette or gcd");
 let digits=0, scale=height;while(scale*10n<P){scale*=10n;digits++;}
 let fp=[1000000007n,1000000009n,998244353n].map(p=>[...M].reduce((s,[k,v])=>mod(s+mod(k,p)**2n*BigInt(v),p),0n).toString());
 return {template:T.name,r,B,n,K:M.size,pairs,pairBlocks,allocated:checks,periodDigits:P.toString().length,heightDigits:height.toString().length,strictHeightPower:digits,fp,attempts,z:z.map(String)};
}
function run(){
 const compactRows=[];for(let T of templates)for(let r of [2,3,4,6,8,12])compactRows.push(compact(T,r));
 const crtRows=[];for(let [idx,r,B] of [[0,3,2],[0,6,3],[1,3,2],[1,4,3],[2,3,2],[2,4,3],[3,2,2],[3,3,3]])crtRows.push(crtexp(templates[idx],r,B));
 return {compactRows,crtRows};
}

console.log(JSON.stringify(run(),null,2));

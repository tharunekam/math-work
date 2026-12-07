// Exact integer constructive lift; no floating-point arithmetic in certificates.
const abs=x=>x<0n?-x:x, mod=(x,p)=>(x%p+p)%p;
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}
function pow(a,e,p){let r=1n;for(;e;e>>=1n,a=a*a%p)if(e&1n)r=r*a%p;return r}
function prime(p){if(p<2n)return false;if(p%2n===0n)return p===2n;for(let d=3n;d*d<=p;d+=2n)if(p%d===0n)return false;return true}
function pair(start){let p=BigInt(start);p+=mod(1n-p,4n);let a=[];for(;a.length<2;p+=4n)if(prime(p))a.push(p);return a}
function root(p){for(let g=2n;g<p;g++){let x=pow(g,(p-1n)/4n,p);if(x*x%p===p-1n)return x}throw Error("no root")}
const norm=u=>u[0]*u[0]+u[1]*u[1],dot=(u,v)=>u[0]*v[0]+u[1]*v[1],det=(u,v)=>u[0]*v[1]-u[1]*v[0];
function round(a,b){return a<0n?-round(-a,b):(2n*a+b)/(2n*b)}
function reduce(P,c){let u=[P,0n],v=[c,1n];for(;;){if(norm(v)<norm(u))[u,v]=[v,u];let q=round(dot(u,v),norm(u));v=[v[0]-q*u[0],v[1]-q*u[1]];if(norm(v)>=norm(u))return [u,v]}}
const fail=x=>{if(!x)throw Error("certificate failure")};

function block(start,N){let p=BigInt(start);p+=mod(1n-p,4n);let a=[];for(;a.length<N;p+=4n)if(prime(p))a.push(p);return a}
function labels(m){
 const h=m-1,M=new Map();
 for(let a of [0,2])for(let b of [-1,1])for(let k=-h;k<=h;k++){let l=[a+k,Math.abs(b+k)];M.set(l.join(","),l)}
 const L=[...M.values()].filter(l=>l[0]!==0||l[1]!==1).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);L.push([0,1]);
 fail(L.length===6*m-4);return L
}
function points(r,t,m){
 const A=[[0n,0n],[0n,2n*t],[-r-t,-r-t],[-r-t,-r+t]],B=[[-r,t],[-t,-r],[t,-r],[-r-2n*t,t]];
 return [A,B].map(C=>Array.from({length:m},(_,j)=>C.map(([x,y])=>[x+BigInt(j)*t,y+BigInt(j)*t])).flat())
}
const val=(r,t,[a,b])=>(r+BigInt(a)*t)**2n+(BigInt(b)*t)**2n;
function lifted(m,starts){
 const L=labels(m),blocks=starts.map(s=>block(s,L.length)),ps=blocks.flat(),M=ps.length;
 let c=0n,P=1n;
 for(const b of blocks)for(let i=0;i<b.length;i++){
  const p=b[i],[a,h]=L[i],z=mod(-BigInt(a)+BigInt(h)*root(p),p);
  c+=P*mod((z-c)*pow(P%p,p-2n,p),p);P*=p
 }
 let [u,v]=reduce(P,c);fail(abs(det(u,v))===P&&norm(v)>=norm(u)&&2n*abs(dot(u,v))<=norm(u));
 const E=(8*m)*(8*m-1)/2+L.length*(L.length-1)/2+1,limit=4*(M+E)+1;
 let found=null;
 for(let k=0;k<=limit;k++){
  let r=u[0]+BigInt(k)*v[0],t=u[1]+BigInt(k)*v[1];
  if(mod(r+t,2n)!==1n||ps.some(p=>mod(t,p)===0n)||gcd(r,t)!==1n)continue;
  const [A,B]=points(r,t,m),values=L.map(l=>val(r,t,l));
  if(new Set([...A,...B].map(z=>z.join(","))).size!==8*m||new Set(values).size!==L.length||values.some(z=>z===0n))continue;
  found={r,t,k,A,B,values};break
 }
 fail(found!==null);
 let {r,t,k,A,B,values}=found,S=new Map,amin=Infinity,bmin=Infinity,cols=B.map(()=>new Map);
 for(let a of A){let R=new Map;
  for(let j=0;j<B.length;j++){let b=B[j],q=norm([a[0]-b[0],a[1]-b[1]]);
   S.set(q,(S.get(q)||0)+1);R.set(q,(R.get(q)||0)+1);cols[j].set(q,(cols[j].get(q)||0)+1)
  }
  amin=Math.min(amin,Math.max(...R.values()))
 }
 bmin=Math.min(...cols.map(c=>Math.max(...c.values())));
 fail(S.size===L.length&&values.every(q=>S.has(q))&&amin>=3&&bmin>=3);
 let g=0n;for(let q of S.keys())g=gcd(g,q);fail(g===1n);
 let divisibilityChecks=0;
 for(let b of blocks)for(let i=0;i<L.length;i++){fail(values[i]%b[i]===0n);divisibilityChecks++}
 let H=[...A,...B].flat().reduce((a,b)=>abs(b)>a?abs(b):a,0n),pmax=ps.reduce((a,b)=>a>b?a:b);
 fail(3n*H*H*pmax<=4n*BigInt(m+2)**2n*BigInt(4*(M+E)+2)**2n*P*P);
 let histogram={};for(let c of S.values())histogram[c]=(histogram[c]||0)+1;
 let saving=0,scaled=H;while(scaled*10n<=P){scaled*=10n;saving++}
 return {m,n:4*m,K:S.size,blocks,r,t,k,selectedPrimes:M,divisibilityChecks,mixedPairs:A.length*B.length,minimumPinnedMax:[amin,bmin],multiplicityHistogram:histogram,relativeHeightDecimalPowers:saving,Pdigits:String(P).length,Hdigits:String(H).length,
   ...(m<=4?{palette:values.map(String)}:{})}
}
function experiment(){
 let out=[];
 for(let m of [1,2,4,8,16,32,64]){
  let starts=[100003,1000003,10000019].slice(0,m===64?2:3);
  out.push(lifted(m,starts));
 }
 return out
}
const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v,2);

console.log(stringify(experiment()));

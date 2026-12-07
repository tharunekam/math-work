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
function lift(blocks){let c=0n,P=1n,ps=blocks.flat();for(let i=0;i<blocks.length;i++)for(let j=0;j<blocks[i].length;j++){const p=blocks[i][j],z=mod(root(p)-(j%2?2n:0n),p);c+=P*mod((z-c)*pow(P%p,p-2n,p),p);P*=p}
let [u,v]=reduce(P,c);fail(abs(det(u,v))===P&&norm(v)>=norm(u)&&2n*abs(dot(u,v))<=norm(u));let best=null,m=BigInt(ps.length);
for(let k=0n;k<=4n*m+1n;k++){let r=u[0]+k*v[0],t=u[1]+k*v[1];if(mod(r+t,2n)!==1n||ps.some(p=>mod(t,p)===0n)||gcd(r,t)!==1n)continue;if(best===null||norm([r,t])<norm(best))best=[r,t]}
fail(best!==null);let [r,t]=best,U=r*r+t*t,V=(r+2n*t)**2n+t*t;
const A=[[0n,0n],[0n,2n*t],[-r-t,-r-t],[-r-t,-r+t]],B=[[-r,t],[-t,-r],[t,-r],[-r-2n*t,t]],N=A.map(a=>B.map(b=>norm([a[0]-b[0],a[1]-b[1]])));
const expected=[[U,U,U,V],[U,V,V,V],[V,U,V,V],[U,U,V,U]];
fail(N.every((row,i)=>row.every((q,j)=>q===expected[i][j]))&&U!==V&&gcd(U,V)===1n&&new Set([...A,...B].map(x=>x.join(","))).size===8);
for(let b of blocks)for(let q of N.flat())fail(b.some(p=>q%p===0n));
let H=[...A,...B].flat().reduce((a,b)=>abs(b)>a?abs(b):a,0n),pmax=ps.reduce((a,b)=>a>b?a:b);
fail(H*H*pmax<=40n*(4n*m+2n)**2n*P*P);
return {blocks,r,t,A,B,U,V,P,H,pmax,reduced:[u,v],matrix:N}
}
function experiment(){let out=[];let starts=[101,1009,10009,100003,1000003,10000019,100000007,1000000007];for(let j=1;j<=starts.length;j++)out.push(lift(starts.slice(0,j).map(pair)));return out}
const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v,2);

console.log(stringify(experiment()));

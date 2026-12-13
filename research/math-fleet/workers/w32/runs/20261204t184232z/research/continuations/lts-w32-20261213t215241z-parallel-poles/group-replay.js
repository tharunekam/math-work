'use strict';
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b];}return a<0n?-a:a;};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([a,b])=>a*a+b*b;
const product=a=>a.reduce((x,y)=>x*y,1n);
function extend(ts,x){x+=x%2n;let used=product(ts.flatMap(t=>[t*t+1n,(t+2n)**2n+1n]));while(gcd(used,(x*x+1n)*((x+2n)**2n+1n))!==1n)x+=2n;return ts.concat(x);}
function make(ts){const g=ts.flatMap(t=>[[t,1n],[t+2n,1n]]),b=g.length,ns=g.map(norm),P=product(ns);
 if(ns.some(n=>n<=1n||n%2n===0n))return null;
 for(let j=0;j<b;j++)for(let k=0;k<j;k++)if(gcd(ns[j],ns[k])!==1n)return null;
 const w=g.map((_,j)=>g.filter((_,k)=>k!==j).reduce(mul,[1n,0n]));
 const A=[],B=[];for(let v=0;v<3**b;v++){
  if(v===(3**b-1)/2)continue;
  let a=v,x=0n,y=0n,par=0;for(let j=b-1;j>=0;j--){const k=a%3;a=Math.floor(a/3);const [u,t]=w[j];if(k===1){x+=u;y+=t;par^=1;}if(k===2){x-=t;y+=u;par^=1;}}
  (par?B:A).push([x,y]);}
 if(A.length!==B.length||new Set(A.concat(B).map(a=>a.join(','))).size!==2*A.length)throw Error('injectivity');
 if(A.concat(B).some(z=>norm(z)>=P))return null;
 return {A,B,P,ns};}
function hist(a){const m=new Map();for(const x of a)m.set(x,(m.get(x)||0)+1);return [...m].sort((a,b)=>a[0]-b[0]);}
function counts(A,B){const K=new Set(),pa=[],pb=B.map(()=>new Map());for(const [x,y] of A){const row=new Map();for(let j=0;j<B.length;j++){const [u,v]=B[j],L=(x-u)**2n+(y-v)**2n;K.add(L);row.set(L,(row.get(L)||0)+1);pb[j].set(L,(pb[j].get(L)||0)+1);}pa.push(Math.max(...row.values()));}
 let h=0n,g=0n;for(const L of [...K].sort((a,b)=>a<b?-1:a>b?1:0)){g=gcd(g,L);h=(1000003n*h+L)%((1n<<127n)-1n);}if(g!==1n)throw Error('nonprimitive');return [K.size,String(h),hist(pa),hist(pb.map(m=>Math.max(...m.values())))];}
function run(){const rows=[];for(const r of [2,3]){const b=2*r,expected=(2*7**b-2*(-1)**b-5**b+(-3)**b)/8-2**(b-1)+b%2-2*r;
 for(const mode of ['compact','separated'])for(const seed of [2n,8n,20n,100n]){let ts=[seed];while(ts.length<r){const t=ts[ts.length-1];ts=extend(ts,mode==='compact'?t+4n:t**4n+100n);}
 const m=make(ts);if(!m)continue;const [K,h,pa,pb]=counts(m.A,m.B);if(K>expected)throw Error('bound');rows.push({r,mode,shifts:ts.map(String),n:m.A.length,expected,K,P:String(m.P),norms:m.ns.map(String),hash:h,pinsA:pa,pinsB:pb});}}
 return rows;}
console.log(JSON.stringify(run()));

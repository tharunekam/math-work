function triangleFirst(){
 const B=65520;let p;for(let m=1;!p;m++){const n=1+m*B;let ok=true;for(let j=2;j*j<=n;j++)if(n%j===0){ok=false;break;}if(ok)p=n;}if(p>1e6)throw Error('oversized split prime');
 const mod=(n,m)=>(n%m+m)%m;
 function pow(a,n){let b=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;return b;}
 let root;for(let a=2;!root;a++){const b=pow(a,(p-1)/B);if([2,3,5,7,13].every(t=>pow(b,B/t)!==1))root=b;}
 const phase=Array.from({length:B},(_,i)=>pow(root,i)),gcd=(a,b)=>b?gcd(b,a%b):a;
 function mon(e,h){const a=phase[mod(h,B)],b=phase[mod(-h,B)];return new Map([[e,[a,b]]]);}
 function put(M,i,a,b){const o=M.get(i)||[0,0],x=mod(o[0]+a,p),y=mod(o[1]+b,p);if(x||y)M.set(i,[x,y]);else M.delete(i);}
 function add(A,B,k=1){const z=new Map(A);for(const [i,[a,b]] of B)put(z,i,k*a,k*b);return z;}
 function conj(A){return new Map([...A].map(([i,[a,b]])=>[-i,[b,a]]));}
 function mul(A,B){const z=new Map();for(const [i,[a,b]] of A)for(const [j,[u,v]] of B)put(z,i+j,a*u,b*v);return z;}
 function rec(A){const a=[...A].filter(([,c])=>c[0]),b=[...conj(A)].filter(([,c])=>c[0]);if(!a.length||!b.length)return true;if(a.length!==b.length)return false;
  a.sort((u,v)=>u[0]-v[0]);b.sort((u,v)=>u[0]-v[0]);const shift=a[0][0]-b[0][0],C=a[0][1][0],D=b[0][1][0];return a.every(([i,[v]],j)=>i-b[j][0]===shift&&(D*v-C*b[j][1][0])%p===0);}
 const cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],max=(a,b)=>cmp(a,b)>0?a:b,min=(a,b)=>cmp(a,b)<0?a:b;
 function near(S,k,h){if(k<0)return near(S,-k,-h);h=mod(h,B);if(!k)return Math.min(h,B-h)<=B/6?S:[];
  const out=[];for(const[l,u]of S){const i=Math.floor((k*l[0]/l[1]+h-B/6)/B)-1,n=Math.ceil((k*u[0]/u[1]+h+B/6)/B)+1;for(let m=i;m<=n;m++){const lo=max(l,[m*B-h-B/6,k]),hi=min(u,[m*B-h+B/6,k]);if(cmp(lo,hi)<0)out.push([lo,hi]);}}return out;}
 const S=[[0,0],[1,0],[0,1]],Q=S.flatMap(([i,j])=>S.map(([k,l])=>[i-k,j-l])),exps=new Set();
 for(const s of [S,Q]){const u=s.flatMap(([i,j])=>s.map(([k,l])=>[i+k,j+l]));for(const[i,j]of u)for(const[k,l]of u)if(j!==l)exps.add(12*(k-i)/(j-l));}
 const L=near(near([[[0,1],[B,1]]],12,0),12,-B/6),U=mon(12,0),a=mon(0,0),c=mon(0,B/6);
 const hits=[],raw=[],orders=[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,18,20,24,30],ph=Array.from({length:B},(_,j)=>j).filter(j=>orders.includes(B/gcd(B,j)));
 for(const k of exps)for(const h of ph){if(k===12&&h===B/2)continue;const E=add(U,mon(k,h)),P=add(E,a,-1),Q=add(E,c,-1),r=rec(P)||rec(Q)||rec(mul(P,conj(Q)));if(!r)continue;raw.push([k,h]);const angular=near(L,k-12,h+B/2);if(!angular.length)continue;if(k===12&&(h===B/3||h===2*B/3))continue;hits.push([k,h]);}
 return {B,p,primitive:root,exps:[...exps],phaseCount:ph.length,raw,hits};}
function triangleSecond(){
 const B=65520;let p;for(let m=1;!p;m++){const n=1+m*B;let ok=true;for(let j=2;j*j<=n;j++)if(n%j===0){ok=false;break;}if(ok)p=n;}if(p>1e6)throw Error('oversized split prime');
 const mod=(n,m)=>(n%m+m)%m;
 function pow(a,n){let b=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;return b;}
 let root;for(let a=2;!root;a++){const b=pow(a,(p-1)/B);if([2,3,5,7,13].every(t=>pow(b,B/t)!==1))root=b;}
 const phase=Array.from({length:B},(_,i)=>pow(root,i)),gcd=(a,b)=>b?gcd(b,a%b):a;
 function mon(e,h){const a=phase[mod(h,B)],b=phase[mod(-h,B)];return new Map([[e,[a,b]]]);}
 function put(M,i,a,b){const o=M.get(i)||[0,0],x=mod(o[0]+a,p),y=mod(o[1]+b,p);if(x||y)M.set(i,[x,y]);else M.delete(i);}
 function add(A,B,k=1){const z=new Map(A);for(const [i,[a,b]] of B)put(z,i,k*a,k*b);return z;}
 function conj(A){return new Map([...A].map(([i,[a,b]])=>[-i,[b,a]]));}
 function mul(A,B){const z=new Map();for(const [i,[a,b]] of A)for(const [j,[u,v]] of B)put(z,i+j,a*u,b*v);return z;}
 function rec(A){const a=[...A].filter(([,c])=>c[0]),b=[...conj(A)].filter(([,c])=>c[0]);if(!a.length||!b.length)return true;if(a.length!==b.length)return false;
  a.sort((u,v)=>u[0]-v[0]);b.sort((u,v)=>u[0]-v[0]);const shift=a[0][0]-b[0][0],C=a[0][1][0],D=b[0][1][0];return a.every(([i,[v]],j)=>i-b[j][0]===shift&&(D*v-C*b[j][1][0])%p===0);}
 const cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],max=(a,b)=>cmp(a,b)>0?a:b,min=(a,b)=>cmp(a,b)<0?a:b;
 function near(S,k,h){if(k<0)return near(S,-k,-h);h=mod(h,B);if(!k)return Math.min(h,B-h)<=B/6?S:[];
  const out=[];for(const[l,u]of S){const i=Math.floor((k*l[0]/l[1]+h-B/6)/B)-1,n=Math.ceil((k*u[0]/u[1]+h+B/6)/B)+1;for(let m=i;m<=n;m++){const lo=max(l,[m*B-h-B/6,k]),hi=min(u,[m*B-h+B/6,k]);if(cmp(lo,hi)<0)out.push([lo,hi]);}}return out;}
 const R=mon(2,0),O=new Map(),one=mon(0,0),C=mon(0,B/6),E=add(R,mon(4,0),-1),W=add(E,C,-1),bar=conj(W),old=[O,one,C,R,E],orders=[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,18,20,24,30],ph=Array.from({length:B},(_,j)=>j).filter(j=>orders.includes(B/gcd(B,j))),hits=[];
 for(let k=-16;k<=16;k++)for(const h of ph){const Y=add(E,mon(k,h));let ok=true;for(const s of old){const d=add(Y,s,-1);if(!rec(d)&&!rec(mul(d,bar))){ok=false;break;}}if(ok)hits.push([k,h]);}
 return {B,p,phaseCount:ph.length,hits};
}
function terminalBounds(){
 function diffs(S){const a=S.flatMap(([i,j])=>S.map(([k,l])=>[i+k,j+l]));return [...new Set(a.flatMap(([i,j])=>a.map(([k,l])=>[i-k,j-l].join(','))))].map(x=>x.split(',').map(Number));}
 function scalar(S){const a=S.flatMap(i=>S.map(j=>i+j));return [...new Set(a.flatMap(i=>a.map(j=>Math.abs(i-j))))].filter(Boolean);}
 const P=[[1,0],[0,1],[0,0]],Q=P.flatMap(([i,j])=>P.map(([k,l])=>[i-k,j-l])),a=new Set(),b=new Set();
 for(const [u,v] of [...diffs(P),...diffs(Q)]){if(!v){if(u)a.add(Math.abs(u));continue;}if(v<0)continue;const S=[0,v,-u],T=S.flatMap(i=>S.map(j=>i-j));for(const i of [...scalar(S),...scalar(T)])a.add(i);}
 const Y=[[1,0],[2,0],[0,1]],YW=Y.flatMap(([i,j])=>[-2,-1,0].map(k=>[i+k,j]));
 for(const [u,v] of [...diffs(Y),...diffs(YW)]){if(!v){if(u)b.add(Math.abs(u));continue;}if(v<0)continue;const S=[0,v,2*v,-u],T=S.flatMap(i=>[0,-v,-2*v].map(j=>i+j));for(const i of [...scalar(S),...scalar(T)])b.add(i);}
 const gcd=(a,b)=>b?gcd(b,a%b):a,small=[...new Set([...a,...b])].sort((x,y)=>x-y),possibleOrders=[];
 for(let o=1;o<=30030*Math.max(...small);o++)if(small.some(i=>i%(o/gcd(o,30030))===0))possibleOrders.push(o);
 return {first:[...a].sort((x,y)=>x-y),second:[...b].sort((x,y)=>x-y),possibleOrders};
}
const first=triangleFirst(),second=triangleSecond(),bounds=terminalBounds();
if(first.hits.length!==2||second.hits.length!==2||bounds.possibleOrders.length!==656)throw Error('terminal projection changed');
console.log(JSON.stringify({first,second,bounds},null,2));

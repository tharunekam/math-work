'use strict';
const gcd=(x,y)=>{while(y!==0n){[x,y]=[y,x%y]}return x<0n?-x:x;};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const norm=([a,b])=>a*a+b*b;
const gp=a=>a.reduce(mul,[1n,0n]);
const MOD=(1n<<127n)-1n;
function make(b,T,S){
 const g=Array.from({length:b},(_,j)=>[BigInt(T+(j+1)*S),1n]);
 const ns=g.map(norm); if(ns.some(n=>n<=1n||n%2n===0n))return null;
 for(let j=0;j<b;j++)for(let k=0;k<j;k++)if(gcd(ns[j],ns[k])!==1n)return null;
 const P=ns.reduce((a,b)=>a*b,1n), w=g.map((_,j)=>gp(g.filter((_,k)=>k!==j)));
 const A=[],B=[];const deleted=(3**b-1)/2;
 for(let word=0;word<3**b;word++){
  if(word===deleted)continue;
  let v=word,x=0n,y=0n,par=0;
  for(let j=b-1;j>=0;j--){let k=v%3;v=Math.floor(v/3);let [u,t]=w[j];
   if(k===1){x+=u;y+=t;par^=1;}else if(k===2){x-=t;y+=u;par^=1;}}
  (par?B:A).push([x,y]);
 }
 if(A.length!==B.length||new Set(A.concat(B).map(x=>x.join(','))).size!==2*A.length)throw Error('injectivity');
 if(A.concat(B).some(x=>norm(x)>=P))return null;
 return {A,B,P,ns};
}
function hist(a){let h=new Map();for(const x of a)h.set(x,(h.get(x)||0)+1);return [...h].sort((a,b)=>a[0]-b[0]);}
function counts(A,B){
 const K=new Set(),pA=[],pB=B.map(()=>new Map());
 for(const [x,y] of A){let m=new Map();for(let j=0;j<B.length;j++){
  const [u,v]=B[j],L=(x-u)**2n+(y-v)**2n; K.add(L);m.set(L,(m.get(L)||0)+1);pB[j].set(L,(pB[j].get(L)||0)+1);
 }pA.push(Math.max(...m.values()));}
 let h=0n,g=0n;for(const L of [...K].sort((a,b)=>a<b?-1:a>b?1:0)){h=(1000003n*h+L)%MOD;g=gcd(g,L);}
 if(g!==1n)throw Error('nonprimitive');
 return [K.size,String(h),hist(pA),hist(pB.map(m=>Math.max(...m.values())))];
}
function sweep(){const out=[];for(let b=3;b<=5;b++){
 const generic=(2*7**b-2*(-1)**b-5**b+(-3)**b)/8-2**(b-1)+b%2,rows=[];
 for(let S=2;S<=40;S+=2)for(let T=-80;T<=80;T+=2){const m=make(b,T,S);if(!m)continue;
 const [K,h,pa,pb]=counts(m.A,m.B);if(K>generic)throw Error('generic bound');
 rows.push([T,S,m.A.length,K,String(m.P),m.ns.map(Number),h,pa,pb]);}
 out.push({b,generic,valid:rows.length,edges:rows.reduce((a,r)=>a+r[2]**2,0),extra:rows.filter(r=>r[3]<generic).length,min_K:rows.length?Math.min(...rows.map(r=>r[3])):null,rows});}
 return out;}
console.log(JSON.stringify(sweep()));

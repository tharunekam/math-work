const replay = function(){
const assert=(x,m)=>{if(!x)throw Error(m)},N=2**26,M=256,mod=x=>(x%N+N)%N;let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const val=x=>{assert(x>0,"zero");let k=0;while(x%2===0){x/=2;k++}return k};let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,labels:0,tangentChecks:0,strictBoundImprovements:0,oldWedgeCertificates:0,convexWedgeCertificates:0,newBeyondOldWedge:0,failures:0};
function run(A){const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=[],L=new Map,G=new Map;let amin=Infinity,bmin=Infinity,K=0;
for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],D=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=val(dx),rr=val(dy);assert(l+rr===val(D),"norm");assert(l+8<=26,"precision");amin=Math.min(amin,l);bmin=Math.min(bmin,rr);K=Math.max(K,l+rr);E.push({D,l,rr,dx,i,j});S.normChecks++}
K-=amin+bmin;let unit=0;
for(const {D,l,rr,dx,i,j} of E){const k=l+rr-amin-bmin,u=D/2**(l+rr),a=l-amin;if(!L.has(D))L.set(D,{k,u,m:0,T:new Set,deg:Array(n).fill(0)});const z=L.get(D);z.m++;z.T.add(M*a+dx/2**l%M);z.T.add(M*a+mod(-dx)/2**l%M);z.deg[i]++;z.deg[j]++;if(!G.has(k))G.set(k,new Map);G.get(k).set(D,u);if(k===0)unit=Math.max(unit,D)}
assert(unit>0&&L.get(unit).m<=n,"unit");
let c0=false,c1=false;
for(const [D,z] of L){const {k,u,m,deg}=z;if(k<=0||k<K-1)continue;S.labels++;let P=new Set,T=[...z.T].sort((a,b)=>a-b);
for(let i=0;i<T.length;i++)for(let j=i+1;j<T.length;j++){const aa=Math.floor(T[i]/M),bb=Math.floor(T[j]/M),x=T[i]%M,y=T[j]%M,delta=bb-aa;if(delta<=0)continue;const pow=delta>=8?0:2**delta;for(const [W,w] of (G.get(k-delta)||new Map)){if(W<=4*D&&(w*x*y-u*(2*pow*x*y-pow*pow*y*y-x*x))%M===0)P.add(W)}}
let B=0;for(const W of P){const w=L.get(W).m,C=4*D-W;B+=w+(P.has(C)?Math.min(w,L.get(C).m):0)}
const wedges=deg.reduce((s,d)=>s+d*(d-1)/2,0);assert(wedges<=B,"capacity");let old=Math.floor((n+B)/2),best=old;
for(let t=1;t<n;t++){assert(4*t*m<=2*wedges+n*t*(t+1),"aggregate tangent");S.tangentChecks++;best=Math.min(best,Math.floor((2*B+n*t*(t+1))/(4*t)))}
assert(m<=best,"bound");if(best<old)S.strictBoundImprovements++;if(old<=n)c0=true;if(best<=n){assert(m<=n,"rare");c1=true}
}
if(c0)S.oldWedgeCertificates++;if(c1){S.convexWedgeCertificates++;assert([...L.values()].filter(z=>z.m<=n).length>=2,"two rare");if(!c0)S.newBeyondOldWedge++}S.configurations++}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}return S;
};
console.log(JSON.stringify(replay(),null,2));

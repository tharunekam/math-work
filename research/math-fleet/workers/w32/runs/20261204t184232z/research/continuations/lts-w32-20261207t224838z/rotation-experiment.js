// Run with node rotation-experiment.js
function experiment(){
 const abs=x=>x<0n?-x:x, mod=(x,m)=>(x%m+m)%m, norm=([x,y])=>x*x+y*y, sub=([x,y],[u,v])=>[x-u,y-v], mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], conj=([x,y])=>[x,-y], gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}, divG=(a,b)=>{const n=norm(b),[x,y]=mul(a,conj(b));if(x%n||y%n)return null;return [x/n,y/n]}, near=(a,b)=>{let q=a/b,r=a%b;if(r<0n){q--;r+=b}return 2n*r>=b?q+1n:q}, gg=(a,b)=>{while(norm(b)){let [x,y]=mul(a,conj(b)),d=norm(b),q=[near(x,d),near(y,d)];[a,b]=[b,sub(a,mul(b,q))]}return a};
 const point=(x,y)=>[BigInt(x),BigInt(y)], range=(lo,hi)=>Array.from({length:hi-lo+1},(_,i)=>lo+i), square=(lo,hi)=>range(lo,hi).flatMap(x=>range(lo,hi).map(y=>point(x,y))), combos=(a,k)=>{let o=[];function rec(i,v){if(v.length===k){o.push(v);return}for(let j=i;j<=a.length-(k-v.length);j++)rec(j+1,[...v,a[j]])}rec(0,[]);return o};
 const Q=(a,b,w)=>norm(sub(mul(conj(w),a),mul(w,b)));
 const Q2=(a,b,[v,u])=>{let [ax,ay]=a,[bx,byCoord]=b,S=norm(a)+norm(b),X=ax*bx+ay*byCoord,Y=ay*bx-ax*byCoord;return (S+2n*X)*u*u-4n*Y*u*v+(S-2n*X)*v*v};
 const bound=(D2,d2)=>{let k=0n;while((k+1n)*(k+1n)*d2<=D2)k++;return k===0n?1n:2n*(k+1n)};
 let pinTests=0,labels=0,collisions=0,strictInjectivePins=0,nonunitPins=0,maxFiber=0; const B=square(-5,5),D2=200n;
 const W=[];for(let v=1;v<=14;v++)for(let u=0;u<=v;u++)if(gcd(BigInt(v),BigInt(u))===1n&&(v+u)%2)W.push(point(v,u));
 for(const w of W)for(const a of square(-4,4)){if(!norm(a))continue;pinTests++;const g=gg(w,a),d=divG(w,g);if(!d)throw Error("gcd");if(norm(g)>1n)nonunitPins++;let bins=new Map();
 for(const b of B){const z=Q(a,b,w);if(z!==Q2(a,b,w))throw Error("quadratic label mismatch");labels++;let k=z.toString();if(!bins.has(k))bins.set(k,[]);bins.get(k).push(b)}
 let m=0;for(const L of bins.values()){m=Math.max(m,L.length);if(BigInt(L.length)>bound(D2,norm(d)))throw Error("circle packing");for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){collisions++;const delta=sub(L[i],L[j]);if(!divG(conj(delta),d)||!divG(mul(a,conj(delta)),w))throw Error("divisibility");}}
 if(norm(d)>D2){strictInjectivePins++;if(m!==1)throw Error("strict injection")}maxFiber=Math.max(maxFiber,m);
 }
 // Complete balanced palettes on two independently selected masks, rejecting actual overlap.
 const tpl=square(-1,1).filter(a=>norm(a)), masks=combos(tpl,4);let completePairs=0,scopes=[];
 for(const w of [point(1,0),point(2,1),point(3,2),point(4,1),point(4,3),point(5,2),point(5,4),point(7,2),point(10,3),point(12,5)]){
 let accepted=0,best=Infinity,witness=null;for(const A of masks)for(const B of masks){let AA=A.map(a=>mul(conj(w),a)),BB=B.map(b=>mul(w,b)),as=new Set(AA.map(String));if(BB.some(b=>as.has(String(b))))continue;accepted++;let pal=new Set(),pal2=new Set();
 for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){const q=norm(sub(AA[i],BB[j]));pal.add(String(q));pal2.add(String(Q2(A[i],B[j],w)));completePairs++}
 if(pal.size!==pal2.size||[...pal].some(x=>!pal2.has(x)))throw Error("complete palette mismatch");if(pal.size<best){best=pal.size;witness={A:A.map(a=>a.map(String)),B:B.map(b=>b.map(String)),palette:[...pal].sort((x,y)=>BigInt(x)<BigInt(y)?-1:1)}}}
 scopes.push({w:w.map(String),accepted,best,witness});
 }
 const pow=(a,k,p)=>{let r=1n;for(;k;k>>=1n,a=a*a%p)if(k&1n)r=r*a%p;return r};
 const inv=(a,p)=>pow(mod(a,p),p-2n,p);
 const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 const dot=(a,b)=>a[0]*b[0]+a[1]*b[1];
 function reduce(a,b){for(;;){if(norm(a)>norm(b))[a,b]=[b,a];let q=near(dot(a,b),norm(a));if(q===0n)return [a,b];b=[b[0]-q*a[0],b[1]-q*a[1]];}}
 // Determinant P lattice in (u,v). All primes in each interval, every pair covered.
 const CRT=[];
 for(const [n,starts] of [[3,[100,700,5000]],[4,[300,1500,8000]],[5,[500,2500,14000]],[6,[1000,5000,25000]]]){
 const A=range(1,n).map(i=>point(i,(i-1)%2)),B=range(1,n).map(i=>point(i,(i-1)%3)); // a1,a2 anchors need (2,0)
 A[1]=point(2,0);
 let t=0n,P=1n,alloc=[],blockCounts=[],weighted=[];
 for(const lo of starts){let primes=range(lo,2*lo-1).filter(p=>p%4===1&&prime(p));if(primes.length<n*n)throw Error("too few primes");
 let mass=0;for(let j=0;j<primes.length;j++){let pn=primes[j],p=BigInt(pn),i=Math.floor((j%(n*n))/n),k=j%n,a=A[i],b=B[k],r=2n;while(pow(r,(p-1n)/2n,p)!==p-1n)r++;r=pow(r,(p-1n)/4n,p);let plus=mod(a[0]+b[0]+r*(a[1]+b[1]),p),minus=mod(a[0]-b[0]+r*(a[1]-b[1]),p);if(!plus||mod(r*r+1n,p))throw Error("split root");let tp=mod(minus*inv(r*plus,p),p);t+=P*mod((tp-t)*inv(P,p),p);P*=p;alloc.push({p,pn,i,k,r,tp,lo});mass+=Math.log(pn)/pn}
 blockCounts.push(primes.length);weighted.push(mass);
 }
 const [a,b]=reduce([P,0n],[t,1n]);let chosen=null;for(let i=-7;i<=7;i++)for(let j=-7;j<=7;j++){let x=BigInt(i)*a[0]+BigInt(j)*b[0],y=BigInt(i)*a[1]+BigInt(j)*b[1];if(gcd(x,y)!==1n||mod(x+y,2n)!==1n)continue;let c=[x,y];if(!chosen||norm(c)<norm(chosen))chosen=c}
 if(!chosen)throw Error("primitive search failed");let [u,v]=chosen,w=[v,u];if(mod(u-t*v,P))throw Error("CRT lattice");
 let AA=A.map(a=>mul(conj(w),a)),BB=B.map(b=>mul(w,b)),as=new Set(AA.map(String));if(BB.some(b=>as.has(String(b))))throw Error("overlap");
 let D=AA.map(a=>BB.map(b=>norm(sub(a,b)))),flat=D.flat(),G=flat.reduce(gcd),pal=new Set(flat.map(String));if(G!==1n)throw Error("nonprimitive spectrum");for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(D[i][j]!==Q2(A[i],B[j],w))throw Error("independent norm");
 let covers=new Set();for(const {p,i,k,r,tp,lo} of alloc){if(mod(D[i][k],p)||mod(u-tp*v,p))throw Error("allocated divisor");const delta=sub(AA[i],BB[k]);if(mod(delta[0]+r*delta[1],p))throw Error("direct split component");covers.add([lo,i,k].join(","))}
 if(covers.size!==starts.length*n*n)throw Error("missing pair block");let H=[...AA,...BB].flat().map(abs).reduce((a,b)=>a>b?a:b),power=0,h=H;while(h*10n<P){h*=10n;power++}
 // Test actual pinned Gaussian divisibility on complete configurations and record coprime pins.
 let coprimePins=0;for(let i=0;i<n;i++){if(norm(gg(w,A[i]))===1n){coprimePins++;if(new Set(D[i].map(String)).size!==n)throw Error("coprime pin not injective")}}
 CRT.push({n,starts,blockCounts,weighted,pairs:n*n,assigned:alloc.length,pairBlocks:covers.size,K:pal.size,primitiveGcd:String(G),relativeHeightPower:power,periodDigits:String(P).length,coprimePins,u:String(u),v:String(v),A:A.map(a=>a.map(String)),B:B.map(b=>b.map(String))});
 }
 return {pinTests,labels,collisions,strictInjectivePins,nonunitPins,maxFiber,completePairs,scopes,CRT};
}
console.log(JSON.stringify(experiment(),null,2));

function replay(){
const P=100000880001937n, F={"5":[1n,2n],"13":[2n,3n],"17":[1n,4n],"29":[2n,5n],"37":[1n,6n],"41":[4n,5n],[String(P)]:[10000044n,1n]};
const mod=(a,p)=>((a%p)+p)%p, prod=x=>x.reduce((a,b)=>a*b,1n);
const eg=(a,b)=>{let x=1n,y=0n;while(b){let q=a/b;[a,b]=[b,a%b];[x,y]=[y,x-q*y]}return [a,x]};
const inv=(a,p)=>{const [d,x]=eg(mod(a,p),p);if(d!==1n)throw Error("nonunit");return mod(x,p)};
const CRT=xs=>{const M=prod(xs.map(x=>x[1]));return [mod(xs.reduce((a,[b,p])=>a+b*(M/p)*inv(M/p,p),0n),M),M]};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], sum=([a,b],[c,d])=>[a+c,b+d], scl=([a,b],s)=>[a*s,b*s], conj=([a,b])=>[a,-b], I=([a,b])=>[-b,a], N=([a,b])=>a*a+b*b, dot=([a,b],[c,d])=>a*c+b*d, ev=([a,b],t,p)=>mod(a+b*t,p), key=a=>a.join(","), gp=a=>a.reduce(mul,[1n,0n]), sub=(a,b)=>sum(a,scl(b,-1n)), ab=x=>x<0n?-x:x, gcd=(a,b)=>eg(ab(a),ab(b))[0], chk=(c,m)=>{if(!c)throw Error(m)};
const floor=(a,b)=>a>=0n?a/b:-((-a+b-1n)/b), nearest=(a,b)=>floor(2n*a+b,2n*b);
const cases=[[[5],[13],2,3,2052],[[5,13],[17,29],2,3,35748],[[5,13],[17,29],4,3,142344],[[5,13,17],[29,37,41],2,3,585036]];
let out=[];
for(const [r,s,t,L,expected] of cases){
const ps=[...r,...s].map(BigInt).concat([P]),Q=prod(ps),m=2**ps.length,J=t*L,M=prod(ps.filter(p=>p<=BigInt(J))),A=[],B=[],seen=new Set();
for(let h=0;h<m;h++){
let S=(h<m/2?r:s).map(BigInt),R=prod(S),f=ps.map((p,j)=>h&(1<<j)?conj(F[String(p)]):F[String(p)]),roots=f.map(([x,y],j)=>mod(-x*inv(y,ps[j]),ps[j])),U=gp(f),C=gp(f.filter((_,j)=>S.includes(ps[j]))),H=gp(f.filter((_,j)=>!S.includes(ps[j]))),v=mul(U,C),W=[];
for(let j=0;j<ps.length;j++){let p=ps[j];if(S.includes(p))continue;let u=roots[j];W.push([mod(-ev(I(C),u,p)*inv(2n*R*ev(conj(U),u,p),p),p),p])}
let [w0,D]=CRT(W),qr=mul([w0,0n],conj(H)),base=sub([w0,0n],mul(H,qr.map(x=>nearest(x,D)))),ls=[];
for(let j=0;j<ps.length-1;j++){let p=ps[j];if(S.includes(p))continue;let x=0n;for(;x<p;x++){let bad=false;for(let b=0;b<J;b++)if(ev(sum(sum(base,scl(H,x)),scl(v,M*BigInt(b))),-roots[j],p)===0n)bad=true;if(!bad)break}chk(x<p,"lift");ls.push([x,p])}
let [ell,period]=CRT(ls),z0;
for(let trial=0n;;trial++){
z0=scl(sum(base,scl(H,ell+trial*period)),2n*R);let zz=Array.from({length:J},(_,j)=>sum(z0,scl(v,2n*R*M*BigInt(j))));
if(zz.some(z=>seen.has(key(z))||ev(z,roots.at(-1),P)===0n||ev(z,-roots.at(-1),P)===0n))continue;
for(const z of zz){seen.add(key(z));B.push({z,b:scl(z,Q),R,h})}break}
for(let j=0;j<t;j++)for(let l=0;l<L;l++){let a=sum(scl(sum(z0,scl(v,2n*R*M*BigInt(j))),Q),scl(I(v),1n+2n*Q*BigInt(l)));A.push({a,h,R});for(let i=0;i<ps.length;i++){const p=ps[i];chk(N(a)%(p*p)===0n&&ev(a,roots[i],p)===0n&&ev(a,-roots[i],p)!==0n,"A square orientation")}}
}
const projections=[];
for(const R0 of [...new Set(B.map(z=>String(z.R)))]){const R=BigInt(R0),zz=B.filter(z=>z.R===R),sizes=[];
 for(let h=0;h<m;h++){
   const f=ps.map((p,j)=>h&(1<<j)?conj(F[String(p)]):F[String(p)]),U=gp(f),CC=gp(f.filter((_,j)=>R%ps[j]===0n)),V=scl(mul(U,CC),R),NV=N(V);
   chk(NV===Q*R**3n,"lattice norm");
   const res=z=>mul(z,conj(V)).map(x=>mod(x,NV)).join(",");
   const counts=new Map();for(const {z} of zz){const k=res(z);counts.set(k,(counts.get(k)||0)+1)}
   sizes.push({h,occupied:counts.size,maxCoset:Math.max(...counts.values())});
 }
 projections.push({R:R0,points:zz.length,maxOccupied:Math.max(...sizes.map(x=>x.occupied)),minOccupied:Math.min(...sizes.map(x=>x.occupied)),maxCoset:Math.max(...sizes.map(x=>x.maxCoset)),injectiveWords:sizes.filter(x=>x.occupied===zz.length).length});
}
const n=A.length;chk(n===B.length&&new Set(A.map(x=>key(x.a))).size===n&&new Set(B.map(x=>key(x.b))).size===n,"balanced");const bs=new Set(B.map(x=>key(x.b)));chk(A.every(x=>!bs.has(key(x.a))),"disjoint");
let K=new Set(),C=0,secants=0,localLabels=new Map(),Dg=0n,maxZ=0n,maxRadius=0n;for(const o of B)if(N(o.z)>maxZ)maxZ=N(o.z);for(const o of [...A.map(x=>x.a),...B.map(x=>x.b)])if(N(o)>maxRadius)maxRadius=N(o);
for(const {a,h} of A){let rows=new Map();for(let j=0;j<n;j++){const {b,z,R,h:hh}=B[j],d=(N(a)+N(b)-2n*dot(a,b));chk(d%Q===0n,"divisor");let k=d/Q;K.add(k);Dg=gcd(Dg,k);for(const p of ps)chk((k%p===0n)===(R%p===0n),"support");if(h===hh){let s=localLabels.get(String(R))||new Set();s.add(k);localLabels.set(String(R),s)}
let old=rows.get(k)||[];for(const i of old){let prev=B[i];chk(prev.R===R,"support distinct");let w=sub(z,prev.z),g=gcd(w[0],w[1]),v=scl(w,1n);const f=ps.map((p,j)=>h&(1<<j)?conj(F[String(p)]):F[String(p)]),U=gp(f),CC=gp(f.filter((_,j)=>R%ps[j]===0n)),V=scl(mul(U,CC),R),NV=N(V);chk(mul(w,conj(V)).every(x=>x%NV===0n),"exact Gaussian coset of attained pair");v=v.map(x=>x/g);chk(g%R===0n&&N(v)%(Q*R)===0n&&Q*R**3n<=4n*maxZ,"radius divisibility");chk(2n*dot(a,v)===Q*dot(sum(z,prev.z),v),"bisector");C++;secants++}old.push(j);rows.set(k,old)}
}
chk(K.size===expected&&Dg===1n&&[...localLabels.values()].every(x=>x.size===L*J),"primary readback comparison");out.push({n,actualPalette:K.size,checkedEdges:n*n,pinnedCollisionPairs:C,secantChecks:secants,localLabels:[...localLabels].map(([R,s])=>[R,s.size]),maxRadiusSquared:String(maxRadius),quotientMaxNorm:String(maxZ),supportRadiusThresholds:[...new Set(B.map(x=>String(x.R)))].map(R=>({R,QR3:String(Q*BigInt(R)**3n),fourX2:String(4n*maxZ)})),primitive:String(Dg),projections,projectionLower:projections.reduce((a,x)=>a+x.maxOccupied,0)})
}
// Separate large-support example, arbitrary 2D masks: all A pins injective across all B.
const ps=[5n,13n,17n,29n],Q=prod(ps),R=65n,S=493n;
let A=[],B=[];for(let h=0;h<16;h++){const f=ps.map((p,j)=>h&(1<<j)?conj(F[String(p)]):F[String(p)]),U=gp(f),roots=f.map(([x,y],j)=>mod(-x*inv(y,ps[j]),ps[j]));let count=0;for(let a=1;a<30&&count<4;a++)for(let b=0;b<30&&count<4;b++){let w=[BigInt(a),BigInt(b)];if(ps.some((p,j)=>ev(w,-roots[j],p)===0n))continue;A.push(mul(mul(U,U),w));count++}chk(count===4,"A fill")}
for(const V of [R,S]){let count=0;for(let rad=1;count<32;rad++)for(let a=-rad;a<=rad&&count<32;a++)for(let b=-rad;b<=rad&&count<32;b++){if(Math.max(Math.abs(a),Math.abs(b))!==rad)continue;let w=[BigInt(a),BigInt(b)];if(ps.some(p=>V%p!==0n&&N(w)%p===0n))continue;B.push({z:scl(w,V),R:V});count++}}
let maxZ=B.reduce((a,x)=>N(x.z)>a?N(x.z):a,0n),K=new Set(),min=64,all=0;for(const a of A){let row=new Set();for(const {z,R:V} of B){chk(Q*V**3n>4n*maxZ,"large support condition");let k=N(sub(a,scl(z,Q)))/Q;for(const p of ps)chk((k%p===0n)===(V%p===0n),"support");row.add(k);K.add(k);all++}min=Math.min(min,row.size)}
chk(min===64,"large support injection");out.push({largeSupportControl:true,n:64,palette:K.size,checkedEdges:all,minPin:min,Q:String(Q),fourX2:String(4n*maxZ),QR3:[String(Q*R**3n),String(Q*S**3n)]});
return out
}
console.log(JSON.stringify(replay(),null,2));

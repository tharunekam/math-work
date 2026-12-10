// Exact integer Gaussian CRT pinned collisions, Node.js, no dependencies.
const abs=x=>x<0n?-x:x, mod=(x,m)=>(x%m+m)%m;
const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const pow=(a,n,m)=>{let v=1n;a=mod(a,m);while(n){if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return v};
const inv=(a,p)=>{if(!mod(a,p))throw Error("nonunit");return pow(a,p-2n,p)};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(a,t)=>a.map(x=>x*t),norm=a=>a[0]**2n+a[1]**2n,conj=a=>[a[0],-a[1]];
const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
function split(p,root){let a=p,b=root;while(b*b>p){[a,b]=[b,a%b]}let c=isqrt(p-b*b);if(b*b+c*c!==p)throw Error("Cornacchia");return [b,c]}
function root(p){for(let a=2n;;a++){if(pow(a,(p-1n)/2n,p)===p-1n)return pow(a,(p-1n)/4n,p)}}
function proth(m){const t=1n<<BigInt(m);for(let k=1n;k<100000n;k+=2n){let p=k*t+1n;for(let a=2n;a<12n;a++)if(pow(a,(p-1n)/2n,p)===p-1n)return {p,k,m,a,pi:split(p,pow(a,(p-1n)/4n,p))}}throw Error("no Proth prime")}
function crt(rs,ps){let x=0n,M=1n;for(let i=0;i<ps.length;i++){let p=ps[i];x+=M*mod((rs[i]-x)*inv(M,p),p);M*=p}return x>M/2n?x-M:x}
function assert(x,m){if(!x)throw Error(m)}
const blocks=[[5n,13n,17n,29n],[101n,109n,113n,137n],[1009n,1013n,1021n,1033n]],r=41n;
function run(b,mode){
 let ps=blocks.slice(0,b).flat(), Q=ps.reduce((a,p)=>a*p,1n), all=[...ps,r],M=Q*r;
 let ios=ps.map(p=>{let [a,c]=split(p,root(p));return mod(a*inv(c,p),p)});
 let words=Array.from({length:4**b},(_,i)=>Array.from({length:b},(_,j)=>(i>>2*j)&3));
 let ix=w=>w.reduce((a,x,j)=>a+x*4**j,0);
 const local=(w,j)=>w[Math.floor(j/4)]===j%4?[-2n,1n]:[0n,-1n];
 const residues=(v,j)=>[mod(v[0]-ios[j]*v[1],ps[j]),mod(v[0]+ios[j]*v[1],ps[j])];
 const point=(pairs,rr=[0n,0n])=>[crt([...pairs.map(([c,o],j)=>mod((c+o)*inv(2n,ps[j]),ps[j])),rr[0]],all),crt([...pairs.map(([c,o],j)=>mod((o-c)*inv(2n*ios[j],ps[j]),ps[j])),rr[1]],all)];
 let baseline=words.map(w=>point(ps.map((_,j)=>local(w,j)))),pts=baseline.map(v=>[...v]), witnesses=[];
 for(let a=0;a<words.length;a+=4){
   let wa=words[a],wb=wa.map((x,j)=>(x+(j===0||mode==="diagonal"?1:0))%4),wc=wa.map((x,j)=>(x+(j===0||mode==="diagonal"?2:0))%4);
   let ib=ix(wb),ic=ix(wc);
   let zl=ps.map((_,j)=>add(local(wa,j),local(wb,j))),zr=ps.map((_,j)=>add(local(wa,j),local(wc,j)));
   let rs=ps.map((p,j)=>{let [c,o]=zl[j], [d,e]=zr[j];if(c===d&&o===e)return 0n;assert((c===0n)!==(d===0n),"switch");return c===0n?inv(ios[j],p):-inv(ios[j],p)});
   let T=crt([...rs,0n],all);if(T%2n)T+=M;let u=[1n,T],v=conj(u);
   let g=point(ps.map((p,j)=>{let U=residues(u,j),V=residues(v,j);return U.map((x,k)=>mod(x?zl[j][k]*inv(x,p):zr[j][k]*inv(V[k],p),p))}),[mod(2n*Q,r),0n]);
   let za=pts[a];pts[ib]=sub(sub(mul(g,u),za),[2n*Q,0n]);pts[ic]=sub(sub(mul(g,v),za),[2n*Q,0n]);
   let C=ps.reduce((v,p,j)=>rs[j]===0n?v*p:v,1n), E=ps.reduce((v,p,j)=>rs[j]!==0n?v*p:v,1n);
   let C0=ps.reduce((v,p,j)=>rs[j]===0n&&!(wa[Math.floor(j/4)]===j%4&&wb[Math.floor(j/4)]===j%4)?v*p:v,1n);
   let D=norm(u),L=norm(mul(g,u));assert(D%E===0n&&D*4n>=C*C&&L%(C0*D)===0n,"rotation budget");
   witnesses.push({a,ib,ic,T,g,C,E,C0,D,L});
 }
 for(let i=0;i<pts.length;i++){assert(pts[i].every(x=>x%r===0n),"r");for(let j=0;j<ps.length;j++)assert(residues(pts[i],j).every((x,k)=>x===mod(local(words[i],j)[k],ps[j])),"type")}
 let max=pts.reduce((m,v)=>norm(v)>m?norm(v):m,0n);
 let cert=proth(max.toString(2).length+30),s=cert.p,delta=cert.pi,pr=split(r,root(r)),q=Q*r*s;
 function lift(pp){return pp.flatMap(v=>[mul(delta,add(v,[Q,0n])),add(mul(delta,v),scale(pr,Q*r))])}
 function stats(A){let keys=new Set(A.map(v=>v.join(",")));assert(keys.size===A.length&&A.every(v=>!keys.has(neg(v).join(","))),"disjoint");
   let labels=new Set(),def=0,maxF=0,G=0n,X=0n;for(let a of A){if(norm(a)>X)X=norm(a);let pin=new Map();for(let v of A){let L=norm(add(a,v));assert(L>0n,"zero");labels.add(L);G=gcd(G,L);pin.set(L,(pin.get(L)||0)+1)}def+=A.length-pin.size;maxF=Math.max(maxF,...pin.values())}return {n:A.length,K:labels.size,pinDeficit:def,maxFiber:maxF,gcd:G,X,subperiod:X<q*q}}
 let A=lift(pts),control=lift(baseline);for(let w of witnesses)assert(norm(add(A[2*w.a],A[2*w.ib]))===norm(add(A[2*w.a],A[2*w.ic])),"actual pin");
 return {b,mode,ps,r,Q,q,cert,ios,words,pts,baseline,A,control,witnesses,stats:stats(A),controlStats:stats(control)};
}
const cases=[];for(let b=1;b<=3;b++)for(let mode of ["local","diagonal"])cases.push(run(b,mode));
const stringify=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?v.toString():v,2);
console.log(stringify(cases));

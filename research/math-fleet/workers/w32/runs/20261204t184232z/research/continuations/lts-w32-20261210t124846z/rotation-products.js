function generate(){
const abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const pow=(a,n,m)=>{let v=1n;a=mod(a,m);while(n){if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return v};
const inv=(a,p)=>{if(!mod(a,p))throw Error("nonunit");return pow(a,p-2n,p)};
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(a,t)=>a.map(x=>x*t),norm=a=>a[0]**2n+a[1]**2n;
const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
function split(p,root){let a=p,b=root;while(b*b>p){[a,b]=[b,a%b]}let c=isqrt(p-b*b);if(b*b+c*c!==p)throw Error("Cornacchia");return [b,c]}
function root(p){for(let a=2n;;a++){if(pow(a,(p-1n)/2n,p)===p-1n)return pow(a,(p-1n)/4n,p)}}
function proth(m){const t=1n<<BigInt(m);for(let k=1n;k<100000n;k+=2n){let p=k*t+1n;for(let a=2n;a<5n;a++)if(pow(a,(p-1n)/2n,p)===p-1n)return {p,k,m,a,pi:split(p,pow(a,(p-1n)/4n,p))}}throw Error("no Proth prime")}
function crt(rs,ps){let x=0n,M=1n;for(let i=0;i<ps.length;i++){let p=ps[i];x+=M*mod((rs[i]-x)*inv(M,p),p);M*=p}return x>M/2n?x-M:x}
function assert(x,m){if(!x)throw Error(m)}
function prime(p){for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return p>1n}
const blocks=[5n,101n,1001n,10001n,100001n].map(start=>{let a=[];for(let p=start;a.length<4;p+=4n)if(prime(p))a.push(p);return a}),r=41n;
function run(b){
 let ps=blocks.slice(0,b+1).flat(),Q=ps.reduce((a,p)=>a*p,1n),all=[...ps,r],M=Q*r;
 let ios=ps.map(p=>{let [a,c]=split(p,root(p));return mod(a*inv(c,p),p)});
 const local=(w,j)=>w[Math.floor(j/4)]===j%4?[-2n,1n]:[0n,-1n];
 const residues=(v,j)=>[mod(v[0]-ios[j]*v[1],ps[j]),mod(v[0]+ios[j]*v[1],ps[j])];
 const point=(pairs,rr=[0n,0n])=>[crt([...pairs.map(([c,o],j)=>mod((c+o)*inv(2n,ps[j]),ps[j])),rr[0]],all),crt([...pairs.map(([c,o],j)=>mod((o-c)*inv(2n*ios[j],ps[j]),ps[j])),rr[1]],all)];
 let T=Array.from({length:b},(_,j)=>crt([...ps.map((p,k)=>k===4*j+2?inv(ios[k],p):k===4*j+1?-inv(ios[k],p):0n),0n],all));
 let products=Array.from({length:2**b},(_,mask)=>T.reduce((u,t,j)=>mul(u,[1n,((mask>>j)&1)?-t:t]),[1n,0n]));
 assert(products.every(u=>norm(u)===norm(products[0])),"equal norms");
 let words=[],baseline=[],pts=[],witnesses=[];
 for(let prefix=0;prefix<4;prefix++){
   let a=Array(b).fill(0).concat(prefix),idx=words.length;
   let targets=products.map((_,mask)=>Array.from({length:b},(_,j)=>1+((mask>>j)&1)).concat(prefix));
   let pin=point(ps.map((_,j)=>local(a,j)));
   let g=point(ps.map((p,j)=>{
      let desired=targets.map(w=>add(local(a,j),local(w,j)));
      let R=products.map(u=>residues(u,j));
      return [0,1].map(k=>{let h=R.findIndex(x=>x[k]!==0n);assert(h>=0,"all zero");let g=mod(desired[h][k]*inv(R[h][k],p),p);assert(R.every((x,i)=>mod(x[k]*g,p)===mod(desired[i][k],p)),"CRT compatibility");return g})
   }),[mod(2n*Q,r),0n]);
   words.push(a,...targets);baseline.push(pin,...targets.map(w=>point(ps.map((_,j)=>local(w,j)))));pts.push(pin,...products.map(u=>sub(sub(mul(g,u),pin),[2n*Q,0n])));
   witnesses.push({pin:idx,targets:targets.map((_,i)=>idx+i+1),g,L:norm(mul(g,products[0]))});
 }
 for(let i=0;i<pts.length;i++){assert(pts[i].every(x=>x%r===0n),"r");for(let j=0;j<ps.length;j++)assert(residues(pts[i],j).every((x,k)=>x===mod(local(words[i],j)[k],ps[j])),"type")}
 let max=pts.reduce((m,v)=>norm(v)>m?norm(v):m,0n);
 let cert=proth(max.toString(2).length+20),s=cert.p,delta=cert.pi,pr=split(r,root(r)),q=Q*r*s;
 function lift(pp){return pp.flatMap(v=>[mul(delta,add(v,[Q,0n])),add(mul(delta,v),scale(pr,Q*r))])}
 function stats(A){let keys=new Set(A.map(v=>v.join(",")));assert(keys.size===A.length&&A.every(v=>!keys.has(neg(v).join(","))),"disjoint");
   let labels=new Set(),def=0,maxF=0,minPin=A.length,G=0n,X=0n;for(let a of A){if(norm(a)>X)X=norm(a);let pin=new Map();for(let v of A){let L=norm(add(a,v));assert(L>0n,"zero");labels.add(L);G=gcd(G,L);pin.set(L,(pin.get(L)||0)+1)}def+=A.length-pin.size;minPin=Math.min(minPin,pin.size);maxF=Math.max(maxF,...pin.values())}return {n:A.length,K:labels.size,pinDeficit:def,minPin,maxFiber:maxF,gcd:G,X,subperiod:X<q*q}}
 let A=lift(pts),control=lift(baseline);for(let w of witnesses)for(let t of w.targets)assert(norm(add(A[2*w.pin],A[2*t]))===s*w.L,"actual pin");
 return {b,ps,r,Q,q,cert,ios,T,products,words,pts,baseline,A,control,witnesses,stats:stats(A),controlStats:stats(control)};
}
return [1,2,3,4].map(run)
}
const cases=generate();
console.log(JSON.stringify(cases,(_,v)=>typeof v==='bigint'?v.toString():v,2));

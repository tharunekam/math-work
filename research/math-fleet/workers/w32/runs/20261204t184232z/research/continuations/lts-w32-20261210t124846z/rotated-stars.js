const fs=require('node:fs');
function rotated(old){
const B=BigInt,mod=(x,m)=>(x%m+m)%m,abs=x=>x<0n?-x:x,gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
const pow=(a,n,m)=>{let v=1n;a=mod(a,m);while(n){if(n&1n)v=v*a%m;a=a*a%m;n>>=1n}return v},inv=(a,p)=>pow(a,p-2n,p);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],scale=(a,t)=>a.map(x=>x*t),norm=a=>a[0]**2n+a[1]**2n;
const assert=(x,m)=>{if(!x)throw Error(m)};
function crt(rs,ps){let x=0n,M=1n;for(let i=0;i<ps.length;i++){let p=ps[i];x+=M*mod((rs[i]-x)*inv(M,p),p);M*=p}return x>M/2n?x-M:x}
function run(c){
 let b=c.b,ps=c.ps.map(B),ios=c.ios.map(B),r=B(c.r),Q=B(c.Q),M=Q*r,s=B(c.cert.p),q=Q*r*s,delta=c.cert.pi.map(B),pr=[5n,4n],all=[...ps,r];
 assert(norm(pr)===r&&norm(delta)===s,"buffer norm");
 const local=(w,j)=>w[Math.floor(j/4)]===j%4?[-2n,1n]:[0n,-1n];
 const residues=(v,j)=>[mod(v[0]-ios[j]*v[1],ps[j]),mod(v[0]+ios[j]*v[1],ps[j])];
 const point=(pairs,rr=[0n,0n])=>[crt([...pairs.map(([c,o],j)=>mod((c+o)*inv(2n,ps[j]),ps[j])),rr[0]],all),crt([...pairs.map(([c,o],j)=>mod((o-c)*inv(2n*ios[j],ps[j]),ps[j])),rr[1]],all)];
 let words=[],baseline=[],pts=[],witnesses=[];
 for(let prefix=0;prefix<4;prefix++){
   let lo=(prefix+1)%4,hi=(prefix+2)%4;
   let T=Array.from({length:b},(_,j)=>crt([...ps.map((p,k)=>k===4*j+hi?inv(ios[k],p):k===4*j+lo?-inv(ios[k],p):0n),0n],all));
   let products=Array.from({length:2**b},(_,mask)=>T.reduce((u,t,j)=>mul(u,[1n,((mask>>j)&1)?-t:t]),[1n,0n]));
   let a=Array(b).fill(prefix).concat(prefix),idx=words.length;
   let targets=products.map((_,mask)=>Array.from({length:b},(_,j)=>((mask>>j)&1)?hi:lo).concat(prefix));
   let pin=point(ps.map((_,j)=>local(a,j)));
   let g=point(ps.map((p,j)=>{
      let desired=targets.map(w=>add(local(a,j),local(w,j)));
      let R=products.map(u=>residues(u,j));
      return [0,1].map(k=>{let h=R.findIndex(x=>x[k]!==0n);assert(h>=0,"all zero");let g=mod(desired[h][k]*inv(R[h][k],p),p);assert(R.every((x,i)=>mod(x[k]*g,p)===mod(desired[i][k],p)),"CRT compatibility");return g})
   }),[mod(2n*Q,r),0n]);
   words.push(a,...targets);baseline.push(pin,...targets.map(w=>point(ps.map((_,j)=>local(w,j)))));pts.push(pin,...products.map(u=>sub(sub(mul(g,u),pin),[2n*Q,0n])));
   witnesses.push({pin:idx,targets:targets.map((_,i)=>idx+i+1),g,T,products,L:norm(mul(g,products[0]))});
 }
 function lift(pp){return pp.flatMap(v=>[mul(delta,add(v,[Q,0n])),add(mul(delta,v),scale(pr,Q*r))])}
 function stats(A){let keys=new Set(A.map(v=>v.join(",")));assert(keys.size===A.length&&A.every(v=>!keys.has(neg(v).join(","))),"disjoint");
   let labels=new Set(),def=0,maxF=0,minPin=A.length,G=0n,X=0n;for(let a of A){if(norm(a)>X)X=norm(a);let pin=new Map();for(let v of A){let L=norm(add(a,v));assert(L>0n,"zero");labels.add(L);G=gcd(G,L);pin.set(L,(pin.get(L)||0)+1)}def+=A.length-pin.size;minPin=Math.min(minPin,pin.size);maxF=Math.max(maxF,...pin.values())}return {n:A.length,K:labels.size,pinDeficit:def,minPin,maxFiber:maxF,gcd:G,X,subperiod:X<q*q}}
 let A=lift(pts),initial=stats(A),best=initial,accepted=[],proposals=0;
 // Shift each entire pin-star by moving pin by h and targets by -h. Preserves all witnessed sums.
 // Optimize actual full palette with a cap at the initial squared physical radius.
 for(let pass=0;pass<2;pass++)for(let wi=0;wi<witnesses.length;wi++){
  const w=witnesses[wi];let pick=null;
  for(let [x,y] of [[1n,0n],[-1n,0n],[0n,1n],[0n,-1n],[1n,1n],[-1n,-1n]]){
    let d=scale([x,y],M),pp=pts.map(v=>[...v]);pp[w.pin]=add(pp[w.pin],d);for(let t of w.targets)pp[t]=sub(pp[t],d);
    let a=lift(pp);if(a.some(v=>norm(v)>initial.X))continue;
    proposals++;let st=stats(a);
    if(st.gcd===1n&&(st.K<best.K||best.gcd!==1n)&&(!pick||st.K<pick.st.K))pick={pp,st,x,y};
  }
  if(pick){pts=pick.pp;best=pick.st;accepted.push({pass,wi,x:pick.x,y:pick.y,K:best.K})}
 }
 A=lift(pts);let control=lift(baseline);
 for(let i=0;i<pts.length;i++){assert(pts[i].every(x=>x%r===0n),"r");for(let j=0;j<ps.length;j++)assert(residues(pts[i],j).every((x,k)=>x===mod(local(words[i],j)[k],ps[j])),"type")}
 for(let w of witnesses)for(let t of w.targets)assert(norm(add(A[2*w.pin],A[2*t]))===s*w.L,"actual pin");
 return {b,ps,r,Q,q,cert:c.cert,ios,words,pts,baseline,A,control,witnesses,initial,stats:stats(A),controlStats:stats(control),accepted,proposals};
}
return old.map(run)}
const cases=rotated(JSON.parse(fs.readFileSync('rotation-products.json','utf8')));
console.log(JSON.stringify(cases,(_,v)=>typeof v==='bigint'?v.toString():v,2));

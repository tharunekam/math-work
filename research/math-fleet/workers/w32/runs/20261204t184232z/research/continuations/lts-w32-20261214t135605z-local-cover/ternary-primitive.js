function run(prior){
const mod=(x,p)=>((x%p)+p)%p,N=(x,y)=>x*x-x*y+y*y,sq=(a,b)=>N(a[0]-b[0],a[1]-b[1]),gcd=(a,b)=>b?gcd(b,a%b):a;
const inv=(a,p)=>{for(let i=1;i<p;i++)if(mod(a*i,p)===1)return i;throw Error("inv")};
const add=(a,b,t=1)=>[a[0]+t*b[0],a[1]+t*b[1]],dot2=(a,b)=>2*a[0]*b[0]+2*a[1]*b[1]-a[0]*b[1]-a[1]*b[0],det=(a,b)=>a[0]*b[1]-a[1]*b[0];
let state=661181;const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
function crt(xs,ps){let P=ps.reduce((a,b)=>a*b,1);return mod(xs.reduce((z,x,i)=>z+x*(P/ps[i])*inv(P/ps[i]%ps[i],ps[i]),0),P)}
function reduce(a,b){for(let step=0;step<100;step++){if(N(...a)>N(...b))[a,b]=[b,a];let q=Math.round(dot2(a,b)/(2*N(...a)));if(!q)return[a,b];b=add(b,a,-q)}throw Error("Gauss")}
function universe(x){
 let {ps,P,offsets,R2}=x,rp=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0)),pts=new Map();
 let tag=z=>ps.map((p,i)=>{let [s,t]=rp[i],[u,v]=offsets[i];return +(mod(z[0]+s*z[1],p)===u)+2*(mod(z[0]+t*z[1],p)===v)});
 for(let w=0;w<3**ps.length;w++){
  let ts=ps.map((_,i)=>1+Math.floor(w/3**i)%3),rs=ps.map((_,i)=>rp[i][ts[i]===2?1:0]),os=ps.map((_,i)=>offsets[i][ts[i]===2?1:0]),r=crt(rs,ps),o=crt(os,ps);
  let cp=[],ys=[];for(let i=0;i<ps.length;i++)if(ts[i]===3){let p=ps[i];cp.push(p);ys.push(mod((offsets[i][0]-offsets[i][1])*inv(mod(rp[i][0]-rp[i][1],p),p),p))}
  let D=cp.reduce((a,b)=>a*b,1),y0=cp.length?crt(ys,cp):0,center=[mod(o-r*y0,P),y0], [a,b]=reduce([P,0],[-mod(r*D,P),D]),dd=det(a,b);
  if(Math.abs(dd)!==P*D)throw Error("index");
  center=add(add(center,a,-Math.round(det(center,b)/dd)),b,-Math.round(det(a,center)/dd));
  for(let i=-10;i<=10;i++)for(let j=-10;j<=10;j++){
    let z=add(add(center,a,i),b,j);if(N(...z)>R2)continue;
    let t=tag(z);if(t.some((v,i)=>v!==ts[i]))continue;
    pts.set(String(z),{z,t,c:t.filter(a=>a===3).length});
  }
 }
 let before=pts.size;
 for(let z of x.A.concat(x.B)){let t=tag(z);if(t.some(a=>!a))throw Error("prior");pts.set(String(z),{z,t,c:t.filter(a=>a===3).length})}
 return {pts:[...pts.values()],before,tag}
}
function assess(A,B,pts,x){
 let ps=x.ps,n=x.n,pa=A.map(i=>pts[i]),pb=B.map(i=>pts[i]),labels=new Map,Z=ps.map(()=>0),theta=ps.map(()=>0),same=ps.map(()=>0),both=ps.map(()=>0),one=ps.map(()=>0),checks=0,core=pa.concat(pb).reduce((s,a)=>s+a.c,0);
 for(let a of pa)for(let b of pb){
  let L=sq(a.z,b.z);if(!L)throw Error("overlap");labels.set(L,(labels.get(L)||0)+1);let div=1n;
  for(let i=0;i<ps.length;i++){let p=ps[i],u=a.t[i],v=b.t[i],opp=(u===1&&v===2)||(u===2&&v===1),sc=u===v&&u!==3,c=+(u===3)+ +(v===3);
   if((L%p!==0)!==opp)throw Error("zero support");Z[i]+=+(L%p===0);theta[i]+=+opp;same[i]+=+sc;both[i]+=+(c===2);one[i]+=+(c===1);div*=BigInt(p)**BigInt(c+ +sc);checks++
  }if(BigInt(L)%div!==0n)throw Error("forced product")
 }
 let ca=ps.map((_,i)=>[1,2,3].map(t=>pa.filter(a=>a.t[i]===t).length)),cb=ps.map((_,i)=>[1,2,3].map(t=>pb.filter(a=>a.t[i]===t).length));
 for(let i=0;i<ps.length;i++){let a=ca[i],b=cb[i];if(theta[i]!==a[0]*b[1]+a[1]*b[0]||same[i]!==a[0]*b[0]+a[1]*b[1]||both[i]!==a[2]*b[2])throw Error("counts")}
 let P=ps.reduce((a,b)=>a*b,1),R2=Math.max(...pa.concat(pb).map(a=>N(...a.z))),spectrum=[...labels.keys()].sort((a,b)=>a-b),replay=new Set();
 for(let a of pa)for(let b of pb){let u=a.z[0]-b.z[0],v=a.z[1]-b.z[1];replay.add(((2*u-v)**2+3*v*v)/4)}
 if(replay.size!==spectrum.length||spectrum.some(a=>!replay.has(a)))throw Error("palette");
 let S=Math.log(P),meanTheta=ps.reduce((s,p,i)=>s+Math.log(p)*theta[i]/(n*n),0),forced=ps.reduce((s,p,i)=>s+Math.log(p)*(2*both[i]+one[i]+same[i])/(n*n),0);
 if(forced>Math.log(4*R2)+1e-9)throw Error("budget");
 return {A:pa.map(a=>a.z),B:pb.map(a=>a.z),A_tags:pa.map(a=>a.t),B_tags:pb.map(a=>a.t),K:spectrum.length,palette:spectrum,R2,gcd:spectrum.reduce(gcd),Z,theta,same,both,one,ca,cb,core,checks,meanTheta,forced,meanDen:meanTheta-Math.log(4*R2)/4}
}
function optimize(pts,x,lambda){
 let n=x.n,idx=new Map(pts.map((a,i)=>[String(a.z),i])),A=x.A.map(a=>idx.get(String(a))),B=x.B.map(a=>idx.get(String(a))),used=new Set(A.concat(B)),counts=new Map(),core=0;
 function update(a,b,d){let L=sq(pts[a].z,pts[b].z),v=(counts.get(L)||0)+d;if(v<0||!L)throw Error("update");if(v)counts.set(L,v);else counts.delete(L)}
 for(let a of A)for(let b of B)update(a,b,1);
 let score=()=>counts.size-lambda*core,best=score(),ba=A.slice(),bb=B.slice();const hist=I=>x.ps.map((p,h)=>[1,2,3].map(t=>I.filter(i=>pts[i].t[h]===t).length)),ca=hist(A),cb=hist(B);
 for(let it=0;it<5000;it++){
  let c=rand()<.5?A:B,op=c===A?B:A,i=Math.floor(rand()*n),a=c[i],j=Math.floor(rand()*pts.length);if(used.has(j))continue;
  let old=score(),delta=pts[j].c-pts[a].c; const C=c===A?ca:cb,O=c===A?cb:ca; let valid=true;for(let h=0;h<x.ps.length;h++){let u=C[h].slice();u[pts[a].t[h]-1]--;u[pts[j].t[h]-1]++;let theta=u[0]*O[h][1]+u[1]*O[h][0];if(theta===0||theta===n*n){valid=false;break}}if(!valid)continue;for(let b of op){update(a,b,-1);update(j,b,1)}core+=delta;let now=score();
  if(now<=old||rand()<Math.exp((old-now)/(.6*(1-it/5000)+.05))){used.delete(a);used.add(j);c[i]=j;for(let h=0;h<x.ps.length;h++){C[h][pts[a].t[h]-1]--;C[h][pts[j].t[h]-1]++}if(now<best){best=now;ba=A.slice();bb=B.slice()}}
  else{core-=delta;for(let b of op){update(j,b,-1);update(a,b,1)}}
 }
 return assess(ba,bb,pts,x)
}
let rows=[];for(let i=0;i<prior.rows.length;i++){let x=prior.rows[i],{pts}=universe(x),seed=661183+1009*i,ex=pts.filter(z=>z.c===0);
 state=seed;let control=optimize(ex,x,0);state=seed;let allowed=optimize(pts,x,0);state=seed;let core=optimize(pts,x,8);
 for(let z of [control,allowed,core])if(z.Z.some(v=>v===0||v===x.n*x.n))throw Error("activity constraint");
 rows.push({ps:x.ps,n:x.n,offsets:x.offsets,priorK:x.K,R2:x.R2,exclusiveCandidates:ex.length,unionCandidates:pts.length,control,allowed,core});
}
return{classification:"RESEARCH_ONLY",rows,summary:{cases:3*rows.length,edges:rows.reduce((s,x)=>s+3*x.n*x.n,0),strictUnion:rows.filter(x=>x.allowed.K<x.control.K).length,tieUnion:rows.filter(x=>x.allowed.K===x.control.K).length,worseUnion:rows.filter(x=>x.allowed.K>x.control.K).length,strictEither:rows.filter(x=>Math.min(x.allowed.K,x.core.K)<x.control.K).length,strictPrimitive:rows.filter(x=>[x.allowed,x.core].some(z=>z.K<x.control.K&&z.gcd===1)).length,primitive:rows.reduce((s,x)=>s+[x.control,x.allowed,x.core].filter(z=>z.gcd===1).length,0),tagChecks:rows.reduce((s,x)=>s+x.control.checks+x.allowed.checks+x.core.checks,0)}}}

console.log(JSON.stringify(run(JSON.parse(require('fs').readFileSync(process.argv[2],'utf8'))),null,2));

function run(){
const mod=(x,p)=>((x%p)+p)%p,N=(x,y)=>x*x-x*y+y*y,sq=(a,b)=>N(a[0]-b[0],a[1]-b[1]),gcd=(a,b)=>b?gcd(b,a%b):a;
const inv=(a,p)=>{for(let i=1;i<p;i++)if(mod(a*i,p)===1)return i;throw Error("inv")};
const add=(a,b,t=1)=>[a[0]+t*b[0],a[1]+t*b[1]],dot2=(a,b)=>2*a[0]*b[0]+2*a[1]*b[1]-a[0]*b[1]-a[1]*b[0],det=(a,b)=>a[0]*b[1]-a[1]*b[0];
let state=665180;const rand=()=>{state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296};
function reduce(P,r){let a=[P,0],b=[-r,1];for(let step=0;step<100;step++){if(N(...a)>N(...b))[a,b]=[b,a];let q=Math.round(dot2(a,b)/(2*N(...a)));if(!q)return[a,b];b=add(b,a,-q)}throw Error("Gauss")}
function family(ps,quotas,offsetMode){
 let P=ps.reduce((a,b)=>a*b,1),rp=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0)),offsets=ps.map(p=>[Math.floor(rand()*p),Math.floor(rand()*p)]);if(offsetMode===0)offsets=ps.map(()=>[0,0]);
 let weights=ps.map(p=>P/p*inv(P/p%p,p)),crt=xs=>mod(xs.reduce((z,x,i)=>z+x*weights[i],0),P),groups=[];
 for(let w=0;w<2**ps.length;w++){
  let rs=ps.map((_,i)=>rp[i][w>>i&1]),os=ps.map((_,i)=>offsets[i][w>>i&1]),r=crt(rs),o=crt(os),[a,b]=reduce(P,r),center=[o,0],D=det(a,b);
  if(Math.abs(D)!==P)throw Error("index");
  let ca=Math.round(det(center,b)/D),cb=Math.round(det(a,center)/D);center=add(add(center,a,-ca),b,-cb);
  let pts=[];for(let i=-12;i<=12;i++)for(let j=-12;j<=12;j++){
   let z=add(add(center,a,i),b,j),good=true;
   for(let h=0;h<ps.length;h++){let p=ps[h],k=w>>h&1,u=mod(z[0]+rp[h][k]*z[1],p),v=mod(z[0]+rp[h][1-k]*z[1],p);if(u!==offsets[h][k])throw Error("CRT");if(v===offsets[h][1-k]){good=false;break}}
   if(good)pts.push(z)
  }
  pts.sort((a,b)=>N(...a)-N(...b)||a[0]-b[0]||a[1]-b[1]);if(pts.length<5*quotas)throw Error("too few");groups.push(pts.slice(0,5*quotas));
 }
 return{P,ps,offsets,groups}
}
function construct(f,q){
 const {groups,ps,P,offsets}=f,ng=groups.length,n=ng*q;
 let A=[],B=[];for(let i=0;i<ng;i++)for(let j=0;j<q;j++){A.push([i,2*j]);B.push([i,2*j+1])}
 let key=(w,j)=>w*10000+j,used=new Set(A.concat(B).map(([w,j])=>key(w,j))),counts=new Map();
 const get=z=>groups[z[0]][z[1]];
 function update(a,b,d){let L=sq(get(a),get(b)),c=(counts.get(L)||0)+d;if(c<0||!L)throw Error("count");if(c)counts.set(L,c);else counts.delete(L)}
 for(let a of A)for(let b of B)update(a,b,1);
 let initial=counts.size,best=initial,bestA=A.map(z=>z.slice()),bestB=B.map(z=>z.slice());
 for(let it=0;it<2600;it++){
  let c=rand()<.5?A:B,op=c===A?B:A,i=Math.floor(rand()*n),a=c[i],b=[a[0],Math.floor(rand()*groups[a[0]].length)];if(used.has(key(...b)))continue;
  let old=counts.size;for(let z of op){update(a,z,-1);update(b,z,1)}let score=counts.size;
  if(score<=old||rand()<Math.exp((old-score)/(.6*(1-it/2600)+.05))){used.delete(key(...a));used.add(key(...b));c[i]=b;if(score<best){best=score;bestA=A.map(z=>z.slice());bestB=B.map(z=>z.slice())}}else for(let z of op){update(b,z,-1);update(a,z,1)}
 }
 A=bestA.map(get);B=bestB.map(get);
 const PA=bestA.map(z=>z[0]),PB=bestB.map(z=>z[0]),spec=new Set(),Z=ps.map(()=>0);let maxL=0,multi=0;
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let L=sq(A[i],B[j]),cnt=0;spec.add(L);maxL=Math.max(maxL,L);for(let h=0;h<ps.length;h++){let dv=L%ps[h]===0,eq=(PA[i]>>h&1)===(PB[j]>>h&1);if(dv!==eq)throw Error("tag exact");Z[h]+=+dv;cnt+=+dv}multi+=+(cnt>=2)}
 if(spec.size!==best||Z.some(x=>2*x!==n*n)||new Set(A.concat(B).map(String)).size!==2*n)throw Error("masks");
 let replay=new Set;for(let a of A)for(let b of B){let x=a[0]-b[0],y=a[1]-b[1];replay.add(((2*x-y)**2+3*y*y)/4)}if(replay.size!==spec.size||[...spec].some(x=>!replay.has(x)))throw Error("replay");
 let R2=Math.max(...A.concat(B).map(z=>N(...z))),D=4*R2,excluded=0,checks=0;
 for(let k=1;k<=Math.floor(n/2);k++){checks++;let left=BigInt(P)**BigInt(2*n-4*k)*BigInt(k)**BigInt(4*k),right=BigInt(D)**BigInt(n)*BigInt(k+n)**BigInt(4*k);if(left>right)excluded=k}
 if(excluded>=best)throw Error("false exclusion");
 // Prior packing floor: 1+4R²/P+4sqrt(R²/P). Test exactly by squaring.
 let packing=Math.floor((1+2*Math.sqrt(R2/P))**2);let test=M=>{let t=BigInt((M-1)*P-4*R2);return t<=0n||t*t<=16n*BigInt(R2)*BigInt(P)};if(!test(packing)||test(packing+1))throw Error("packing floor");
 return{ps,P,offsets,q,n,A,B,PA,PB,initialK:initial,K:best,palette:[...spec].sort((a,b)=>a-b),R2,D,maxL,Z,multi,gcd:[...spec].reduce(gcd),belowScalarPeriod:D<P*P,aboveNormPeriod:D>P,exactExcluded:excluded,exactChecks:checks,oldPacking:packing,oldLower:Math.ceil(n/packing)}
}
let rows=[];for(let ps of [[7,13,109,127],[19,31,193,211]])for(let o of [0,1])for(let q of [1,2,4])rows.push(construct(family(ps,q,o),q));
return{classification:"RESEARCH_ONLY",seed:665180,rows,summary:{cases:rows.length,completeEdges:rows.reduce((s,x)=>s+x.n*x.n,0),tagChecks:rows.reduce((s,x)=>s+x.n*x.n*x.ps.length,0),exactChecks:rows.reduce((s,x)=>s+x.exactChecks,0),strictPackingImprovement:rows.filter(x=>x.exactExcluded+1>x.oldLower).length,primitive:rows.filter(x=>x.gcd===1).length,subScalarAndAboveNorm:rows.filter(x=>x.belowScalarPeriod&&x.aboveNormPeriod).length,strictPaletteImprovements:rows.filter(x=>x.K<x.initialK).length}}
}
console.log(JSON.stringify(run(),null,2));

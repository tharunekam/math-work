// Reconstruct committed scalar masks with a separate coordinate implementation.
function replay(data){
const check=(v,m)=>{if(!v)throw Error(m)},N=p=>p[0]**2n+p[1]**2n,inner=(p,q)=>p[0]*q[0]+p[1]*q[1],det=(p,q)=>p[0]*q[1]-p[1]*q[0],minus=(p,q)=>[p[0]-q[0],p[1]-q[1]],sgn=x=>x<0n?-x:x;
let summary={cases:0,completePairs:0,coreChecks:0,witnessPairs:0,nonlocalWitnessPairs:0,uniqueLineMembershipTests:0,constructedLargerRadius:0};
for(const c of data.results){
 let U=[[1n,0n]];for(let [x,y] of c.factors.map(f=>f.map(BigInt)))U=U.flatMap(([a,b])=>[[a*x-b*y,a*y+b*x],[a*x+b*y,b*x-a*y]]);
 const Q=BigInt(c.Q),T=BigInt(c.T),q=T*T+1n,W=Q*q,n=c.n,s=c.s,m=U.length;
 check(U.every(u=>N(u)===Q),"equal norm");
 const A=(h,x)=>{let[a,b]=U[h];return [q*(a*x-b*q),q*(b*x+a*q)]},B=(h,y,sg)=>{let[a,b]=U[h],e=q*q+BigInt(sg)*2n*T*y,d=(q-2n)*y;return [a*d-b*e,b*d+a*e]};
 const X=c.scalarsA.map(a=>a.map(BigInt)),P=X.flatMap((a,h)=>a.map(x=>A(h,x))),[a,b]=U[0],u=a*a-b*b,v=-2n*a*b,e=1n-T*T,f=-2n*T,corner=[u*e-v*f,u*f+v*e];P.push(corner);
 const locate=p=>{let z=[];for(let h=0;h<m;h++)for(const sign of [-1,1]){let o=B(h,0n,sign),d=minus(B(h,1n,sign),o);summary.uniqueLineMembershipTests++;if(det(minus(p,o),d)===0n)z.push(h+":"+sign)}return z.join(",")};
 for(const [name,kname,rname,crossname] of [["scalarsB","K","radiusSquared","crossAngleLabels"],["controlScalarsB","controlK","controlRadiusSquared","controlCrossAngleLabels"]]){
  const R=c[name].flatMap((ys,h)=>ys.map(([y,sg])=>B(h,BigInt(y),sg)));R.push([-corner[0],corner[1]]);
  check(P.length===n&&R.length===n&&new Set([...P,...R].map(x=>x.toString())).size===2*n,"sizes and disjoint");
  check([...P,...R].reduce((t,p)=>N(p)>t?N(p):t,0n)===BigInt(c[rname])&&BigInt(c[rname])<W**4n,"radius");
  const K=new Set(),bins=new Map();let G=0n;function gcd(a,b){if(!b)return sgn(a);return gcd(b,a%b)}
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){
   let L=N(P[i])+N(R[j])-2n*inner(P[i],R[j]);check(L>0n,"distance positive");K.add(L);G=gcd(G,L);summary.completePairs++;
   if(i<n-1&&j<n-1){check(L%W===0n&&gcd(L/W,W)===1n,"core valuation");summary.coreChecks++;if(!bins.has(L))bins.set(L,new Set());bins.get(L).add(inner(U[Math.floor(i/s)],U[Math.floor(j/s)]))}
  }check(G===1n&&K.size===c[kname]&&[...bins.values()].filter(x=>x.size>1).length===c[crossname],"palette primitive and cross-angle");
  if(name==="scalarsB"){let wp=new Set(),wl=new Set(),pins=new Set();for(const [h,p,r] of c.witness){
   let p1=B(p[0],BigInt(p[1]),p[2]),p2=B(r[0],BigInt(r[1]),r[2]);check(R.some(x=>x.toString()===p1.toString())&&R.some(x=>x.toString()===p2.toString())&&p1.toString()!==p2.toString(),"attained endpoints");
   check(inner(U[h],U[p[0]])!==inner(U[h],U[r[0]]),"two bins");
   if(c.mode==="unique-nonlocal")check(h!==p[0]&&h!==r[0]&&locate(p1)===p[0]+":"+p[2]&&locate(p2)===r[0]+":"+r[2],"unique nonlocal");
   for(const x of X[h]){const pin=A(h,x),L=N(minus(pin,p1));check(L===N(minus(pin,p2))&&bins.get(L).size>1,"actual pair");wp.add(pin.toString()+"/"+[p1.toString(),p2.toString()].sort().join("/"));wl.add(L);pins.add(pin.toString())}
  }check(wp.size===c.witnessPairs&&wl.size===c.witnessLabels&&pins.size===c.pins,"witness tally");summary.witnessPairs+=wp.size;if(c.mode==="unique-nonlocal")summary.nonlocalWitnessPairs+=wp.size;}
 }
 summary.cases++;if(BigInt(c.radiusSquared)>BigInt(c.controlRadiusSquared))summary.constructedLargerRadius++;
}return summary}
const fs=require('fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(__dirname+'/cross-angle-reflection.json','utf8'))),null,2));

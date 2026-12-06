"use strict";
const fs=require("fs");
function experiment(input){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}, norm=v=>{let g=v.reduce(gcd,0n);if(!g)return v; if(v.find(x=>x!==0n)<0n)g=-g;return v.map(x=>x/g)}, key=v=>v.join(","), sq=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n;
 const isqrt=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)/2n;if(y>=x)return x;x=y}};
 const point=(x,y,h)=>{let g=gcd(gcd(x,y),h);if(h<0n)g=-g;return [x/g,y/g,h/g]};
 function circle(a,b,c){let r=sq(a,b),s=sq(a,c);return norm([r-s,2n*(s*b[0]-r*c[0]),2n*(s*b[1]-r*c[1]),r*(c[0]**2n+c[1]**2n)-s*(b[0]**2n+b[1]**2n)])}
 function intersections(f,g){
  const [a,b,c,d]=f,[e,h,i,j]=g;
  if(a===0n&&e===0n){let det=b*i-c*h;if(!det)return [];let p=point(c*j-d*i,d*h-b*j,det);return [{key:"r:"+key(p),p}]}
  const L=norm(a===0n?f.slice(1):e===0n?g.slice(1):[e*b-a*h,e*c-a*i,e*d-a*j]);
  const [l,m,k]=L;if(!l&&!m)return [];
  const [q,r,s,t]=a===0n?g:f;
  let ux,vx,uy,vy,H;
  if(m){[ux,vx,uy,vy,H]=[m,0n,-l,-k,m]}else{[ux,vx,uy,vy,H]=[0n,-k,l,0n,l]}
  const P=norm([q*(ux*ux+uy*uy),2n*q*(ux*vx+uy*vy)+H*(r*ux+s*uy),q*(vx*vx+vy*vy)+H*(r*vx+s*vy)+t*H*H]);
  const [A,B,C]=P,D=B*B-4n*A*C;
  if(D<0n)return [];
  const z=isqrt(D);
  if(z*z===D){return [...new Set([(-B+z).toString(),(-B-z).toString()])].map(v=>{const num=BigInt(v),den=2n*A,p=point(ux*num+vx*den,uy*num+vy*den,H*den);return {key:"r:"+key(p),p}})}
  return [{key:"q:"+key(L)+":"+key(P),q:[-ux*B+2n*A*vx,ux,-uy*B+2n*A*vy,uy,2n*A*H,D]}]
 }
 function getDistances(A,B,pole){
  const mul=(a,b,D)=>[a[0]*b[0]+D*a[1]*b[1],a[0]*b[1]+a[1]*b[0]];
  const [X,U,Y,V,H,D]=pole?.q??(pole?.p?[pole.p[0],0n,pole.p[1],0n,pole.p[2],0n]:[0n,0n,0n,0n,1n,0n]);
  function f(a){const x=H*a[0]-X,y=H*a[1]-Y;return [x*x+y*y+D*(U*U+V*V),-2n*(x*U+y*V)]}
  const rows=A.map(a=>B.map(b=>{const r=sq(a,b);if(!pole)return r.toString();const [s,t]=mul(f(a),f(b),D);let den=s*s-D*t*t;if(!den)throw Error("forbidden pole");let u=r*s,v=-r*t,g=gcd(gcd(u,v),den);if(den<0n)g=-g;return key([u/g,v/g,den/g])}));
  let C=0;const energy=arr=>{let m=new Map;for(const v of arr)m.set(v,(m.get(v)||0)+1);return [...m.values()].reduce((s,x)=>s+x*(x-1)/2,0)};
  for(const r of rows)C+=energy(r);for(let j=0;j<B.length;j++)C+=energy(rows.map(r=>r[j]));
  return {palette:new Set(rows.flat()).size,C};
 }
 function scope(name,A,B){
  const n=A.length, forbidden=new Set([...A,...B].map(p=>"r:"+key([...p,1n]))), map=new Map;
  for(const [X,Y] of [[A,B],[B,A]])for(const a of X)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let f=circle(a,Y[i],Y[j]),k=key(f);if(map.has(k))map.get(k).w++;else map.set(k,{f,w:1})}
  const curves=[...map.values()], baseline=getDistances(A,B,null);
  let max=baseline.C,best=null,rat=0,quad=0,pairs=0;
  let single=Math.max(...curves.map(c=>c.w)); // each curve contains infinitely many admissible real points
  for(let i=0;i<curves.length;i++){
   let m=new Map;for(let j=i+1;j<curves.length;j++){
    pairs++;
    for(const p of intersections(curves[i].f,curves[j].f)){
     if(forbidden.has(p.key))continue;
     if(p.p)rat++;else quad++;
     const t=m.get(p.key);if(t)t.w+=curves[j].w;else m.set(p.key,{p,w:curves[j].w});
    }
   }
   for(const t of m.values())if(curves[i].w+t.w>max){max=curves[i].w+t.w;best=t.p}
  }
  if(single>max)throw Error("single curve winner: needs separate witness");
  const actual=getDistances(A,B,best);
  if(actual.C!==max)throw Error("incidence recount mismatch "+name+" "+max+" "+actual.C);
  let lower=1;for(let K=1;K<=n;K++){let q=Math.floor(n/K),r=n%K,need=2*n*((K-r)*q*(q-1)/2+r*(q+1)*q/2);if(need<=max){lower=K;break}}
  // independent ratio computation at similarity: rows/cols counted by unordered exact pair comparisons
  let check=0;for(const [X,Y] of [[A,B],[B,A]])for(const a of X)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(sq(a,Y[i])===sq(a,Y[j]))check++;
  if(check!==baseline.C)throw Error("baseline mismatch");
  return {name,n,curves:curves.length,totalWeights:curves.reduce((s,c)=>s+c.w,0),pairs,rat,quad,baseline,max,lower,winningPole:best?(best.p?{p:best.p.map(String)}:{q:best.q.map(String)}):null,actual,A:A.map(p=>p.map(String)),B:B.map(p=>p.map(String))}
 }
 const results=[];
 for(let j=0;j<input.length;j++)for(const n of [4,6,8]){
  const pts=input[j].nearest512.slice(0,2*n).map(t=>t.xy.map(BigInt));results.push(scope("separated-"+(j+1),pts.filter((_,i)=>!(i%2)),pts.filter((_,i)=>i%2)));
 }
 for(const n of [4,6,8]){
  const pts=[];for(let x=-4;x<=4;x++)for(let y=-4;y<=4;y++)pts.push([BigInt(x),BigInt(y)]);
  pts.sort((a,b)=>Number(sq(a,[0n,0n])-sq(b,[0n,0n]))||Number(a[0]-b[0])||Number(a[1]-b[1]));
  results.push(scope("compact",pts.filter(p=>(p[0]+p[1])%2n===0n).slice(0,n),pts.filter(p=>(p[0]+p[1])%2n!==0n).slice(0,n)));
 }
 return results;
}
const input=process.argv.slice(2).map(p=>JSON.parse(fs.readFileSync(p,"utf8")));
console.log(JSON.stringify(experiment(input),null,2));

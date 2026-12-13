// Exact direct-reflection replay; no distance-palette computation or fiber counting.
function review(data){
 const norm=z=>z[0]*z[0]+z[1]*z[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],key=z=>z.join(",");
 const units=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]];
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
 function reflections(A,B){
  let lines=new Map(),lookup=new Set(B.map(key));
  for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
   let x=A[j][0]-A[i][0],y=A[j][1]-A[i][1],g=gcd(x,y);x/=g;y/=g;
   if(x<0n||(x===0n&&y<0n)){x=-x;y=-y}
   const c=x*A[i][1]-y*A[i][0],k=[x,y,c].join(",");
   if(lines.has(k))lines.get(k).weight++;else lines.set(k,{x,y,c,weight:1});
  }
  let T=0,budget=0,eligible=0,fixed=0,checks=0,weightedChecks=0;
  for(const {x,y,c,weight} of lines.values()){
   const D=x*x+y*y;let e=0,f=0,m=0;
   for(const [u,v] of B){checks++;const t=2n*(x*v-y*u-c);if(t===0n){e++;f++;continue}if(t%D!==0n)continue;e++;const q=t/D;if(lookup.has(key([u+y*q,v-x*q])))m++}
   if(m%2!==0||m>e-f)throw Error("reflection count");
   T+=weight*m/2;budget+=weight*Math.floor((e-f)/2);eligible+=weight*e;fixed+=weight*f;weightedChecks+=weight*B.length;
  }
  return {T,budget,eligible,fixed,checks,weightedChecks,lines:lines.size};
 }
 function grid(n){let R=Math.ceil(Math.sqrt(2*n))+2,g=[[],[]];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)g[((x+y)%2+2)%2].push([BigInt(x),BigInt(y)]);for(let a of g)a.sort((a,b)=>Number(norm(a)-norm(b))||Number(a[0]-b[0])||Number(a[1]-b[1]));return g.map(a=>a.slice(0,n))}
 let out=[];
 for(const c of data){
  let A=[],pool=c.pool.map(z=>z.map(BigInt));
  for(let m=0;m<(1<<pool.length);m++){if(m.toString(2).replace(/0/g,"").length>c.f)continue;let g=pool.reduce((z,w,i)=>mul(z,[w[0],m>>i&1?-w[1]:w[1]]),[1n,0n]);for(let x=1;x<=c.h;x++)for(let y=0;y<c.w;y++)A.push(mul(g,[2n*BigInt(x),2n*BigInt(y)]))}
  let base=pool.reduce(mul,[1n,0n]);
  // Compare best parallel and best orthogonal, except use zero-collision orthogonal at n=256.
  const chosen=[...c.records.filter(q=>q.rotation===0).sort((a,b)=>a.K-b.K).slice(0,A.length===256?0:1),...(A.length===256?c.records.filter(q=>q.rotation===1&&q.sides.every(s=>s.E===0)).slice(0,1):c.records.filter(q=>q.rotation===1).sort((a,b)=>a.K-b.K).slice(0,1))];
  for(const q of chosen){const t=mul(base,units[q.shift]),B=A.map(z=>{const w=mul(z,units[q.rotation]);return [w[0]+t[0],w[1]+t[1]]});let sides=[reflections(A,B),reflections(B,A)];if(!sides.every((s,j)=>s.T===q.sides[j].T&&s.T<=s.budget))throw Error("fan mismatch");out.push({n:A.length,rotation:q.rotation,shift:q.shift,K:q.K,S:q.S,sides})}
  let [C,D]=grid(A.length),sides=[reflections(C,D),reflections(D,C)];if(!sides.every((s,j)=>s.T===c.grid.sides[j].T))throw Error("grid mismatch");out.push({n:A.length,control:"parity disk",K:c.grid.K,S:c.grid.S,sides});
 }
 return out;
}
const data=JSON.parse(require('fs').readFileSync(process.argv[2]||'orthogonal-fan.json','utf8'));
console.log(JSON.stringify(review(data),null,2));

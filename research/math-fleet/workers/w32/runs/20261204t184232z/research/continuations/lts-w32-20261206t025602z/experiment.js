function experiment(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const tuple=[[[5,13],[29,37],[101,109]],[[13,17],[53,61],[181,193]],[[5,17],[41,73],[257,269]]];
 let seed=66126;
 const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed;};
 const out=[];
 for(const blocks of tuple)for(const n of [16,32,64,128]){
  const R=Math.ceil(Math.sqrt(64*n)),all=[[],[]];
  for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(x*x+y*y<=R*R)all[(x+y)&1].push([x,y]);
  for(const a of all)a.sort((p,q)=>p[0]**2+p[1]**2-q[0]**2-q[1]**2||p[0]-q[0]||p[1]-q[1]);
  const base=all.map(a=>a.slice(0,n));
  const pool=all.map(a=>{const set=new Set(Array.from({length:n*2},(_,i)=>i));while(set.size<Math.min(a.length,Math.max(512,8*n)))set.add(rand()%a.length);return [...set].map(i=>a[i]);});
  const hit=t=>blocks.reduce((s,ps)=>s+Number(ps.some(p=>t%p===0)),0);
  const evalMask=(A,B)=>{const hist=new Map();let E=0,E3=0;for(const a of A)for(const b of B){const t=norm(a,b),h=hit(t);E+=Number(h>=2);E3+=Number(h===3);hist.set(t,(hist.get(t)||0)+1);}return {E,E3,K:hist.size,gcd:[...hist.keys()].reduce(gcd,0),hist:[...hist].sort((a,b)=>a[0]-b[0])};};
  let [A,B]=base;const start=evalMask(A,B);
  for(let round=0;round<8;round++){
   const side=round%2,other=side?A:B;
   const ranked=pool[side].map((p,i)=>{let h2=0,h3=0;const hist=new Set();for(const q of other){const t=norm(p,q),h=hit(t);h2+=Number(h>=2);h3+=Number(h===3);hist.add(t);}return {p,i,h2,h3,k:hist.size};}).sort((a,b)=>b.h2-a.h2||b.h3-a.h3||a.k-b.k||a.i-b.i);
   if(side)B=ranked.slice(0,n).map(o=>o.p);else A=ranked.slice(0,n).map(o=>o.p);
  }
  const end=evalMask(A,B);
  let cert=null;const eta=end.E/(n*n);
  if(eta*n>=16){
   const k=Math.floor(Math.sqrt(eta*n/4)),M=Math.ceil(4/eta),cells=new Map();
   for(const a of A){const ix=Math.min(k-1,Math.floor((a[0]+R)*k/(2*R))),iy=Math.min(k-1,Math.floor((a[1]+R)*k/(2*R))),key=ix+","+iy;if(!cells.has(key))cells.set(key,[]);cells.get(key).push(a);}
   let groups=[];for(const cell of cells.values())for(let i=0;i<cell.length;i+=M)groups.push(cell.slice(i,i+M));
   let W=0,P=0,best=-1,pair=null,diameter2=0;
   for(const G of groups)for(let i=0;i<G.length;i++)for(let j=i+1;j<G.length;j++){const c=B.filter(b=>hit(norm(G[i],b))>=2&&hit(norm(G[j],b))>=2).length;W+=2*c;P+=2;if(c>best){best=c;pair=[G[i],G[j]];}diameter2=Math.max(diameter2,norm(G[i],G[j]));}
   if(groups.length>eta*n/2+1e-9||W<end.E||best+1e-9<eta*eta*n/4||diameter2>128*R*R/(eta*n)+1e-9)throw Error("certificate failed");
   cert={k,M,groups:groups.length,W,P,best,pair,diameter2};
  }
  out.push({blocks,n,R,A,B,start:{E:start.E,E3:start.E3,K:start.K},end,cert});
 }
 return out;
}
function review(rows){
 let pairs=0,checks=0,certs=0;
 for(const row of rows){
  const {A,B,n,blocks,R,end,cert}=row;
  const roots=blocks.map(ps=>ps.map(p=>[BigInt(p),BigInt(Array.from({length:p},(_,i)=>i).find(i=>i*i%p===p-1))]));
  const hits=(a,b)=>{const x=BigInt(a[0])-BigInt(b[0]),y=BigInt(a[1])-BigInt(b[1]);return roots.filter(ps=>ps.some(([p,r])=>(x+r*y)%p===0n||(x-r*y)%p===0n)).length;};
  const ids=new Set([...A,...B].map(p=>p.join(",")));if(ids.size!==2*n||[...A,...B].some(([x,y])=>x*x+y*y>R*R))throw Error("mask");
  const hist={};let E=0,E3=0;
  for(const a of A)for(const b of B){const [x,y]=a.map(BigInt),[u,v]=b.map(BigInt);const t=x*x+y*y+u*u+v*v-2n*(x*u+y*v);const h=hits(a,b);E+=Number(h>=2);E3+=Number(h===3);hist[t]=(hist[t]||0)+1;pairs++;}
  const h2=Object.entries(hist).map(([k,v])=>[Number(k),v]).sort((a,b)=>a[0]-b[0]);
  if(JSON.stringify(h2)!==JSON.stringify(end.hist)||E!==end.E||E3!==end.E3||h2.length!==end.K)throw Error("independent recount");
  checks+=h2.length;
  if(cert){const c=B.filter(b=>cert.pair.every(a=>hits(a,b)>=2)).length;if(c!==cert.best)throw Error("pair");certs++;}
 }
 return {pairs,checks,certs};
}
const rows=experiment(); console.log(JSON.stringify({rows,review:review(rows)},null,2));

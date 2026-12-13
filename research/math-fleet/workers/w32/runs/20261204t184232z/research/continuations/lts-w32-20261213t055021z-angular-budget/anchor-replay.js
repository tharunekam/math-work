// Independent selected-case replay. Read anchor-free.json with Node.js.
const a=JSON.parse(require("fs").readFileSync(process.argv[2]||"anchor-free.json","utf8"));
let reports=[];
for(const c of a){
 const p=c.blocks.flat(),ps=c.primes.map(BigInt),P=BigInt(c.P);let tags=[0];for(let b=0;b<c.blocks.length;b++)tags=tags.flatMap(t=>[0,1,2,3].map(j=>t+(1<<(4*b+j))));
 function point(s,x,y){let X=BigInt(x),Y=BigInt(y);for(let j=0;j<p.length;j++){let u=BigInt(p[j][0]),v=BigInt(p[j][1])*((s>>j)&1?-1n:1n);[X,Y]=[u*X-v*Y,v*X+u*Y]}return [X,Y]}
 function norm(z){return z[0]**2n+z[1]**2n}
 function label(a,b){return norm(a)+norm(b)-2n*(a[0]*b[0]+a[1]*b[1])}
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 let A=tags.flatMap(t=>Array.from({length:c.h},(_,j)=>Array.from({length:c.w},(_,k)=>point(t,2*(j+1),2*k))).flat());
 for(let q of c.selected){
  const uv=[[1,0],[0,1],[-1,0],[0,-1]][q.shift],s=point(q.tau,...uv);
  const B=A.map(([x,y])=>q.rot?[s[0]-y,s[1]+x]:[s[0]+x,s[1]+y]);
  let C=A.map(a=>B.map(b=>label(a,b))),K=new Set(C.flat()),G=C.flat().reduce(gcd,0n);
  const inj=C.every(row=>new Set(row).size===c.n)&&A.every((_,i)=>new Set(C.map(row=>row[i])).size===c.n);
  let covered=0;for(let i=0;i<c.n;i++)for(let j=0;j<c.n;j++)for(let l=0;l<p.length;l++)if(!((tags[Math.floor(i/(c.h*c.w))]|tags[Math.floor(j/(c.h*c.w))]|q.tau)&(1<<l))){if(C[i][j]%ps[l])throw Error("coverage");covered++}
  let R2=[...A,...B].map(norm).reduce((x,y)=>x>y?x:y);
  if(K.size!==q.K||G!==1n||!inj||R2!==BigInt(q.R2)||covered!==q.cover||R2>=P*P||new Set([...A,...B].map(z=>z.join(","))).size!==2*c.n)throw Error("replay failure");
  reports.push({n:c.n,rot:q.rot,tau:q.tau,shift:q.shift,K:K.size,primitive:true,all_pins_injective:inj,edges:c.n*c.n,covered,subperiod:true});
 }
}
console.log(JSON.stringify(reports,null,2));

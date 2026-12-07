import assert from "node:assert/strict";import fs from "node:fs";
const here=new URL("./",import.meta.url),read=p=>JSON.parse(fs.readFileSync(new URL(p,here),"utf8"));
function allowedParent(data,n,k,q,allowTriangle){
 const good=[];
 data.forEach((w,idx)=>{
  w=[...w].map(Number);const nc=Math.max(...w)+1;if(nc>k+1)return;
  const D=Array.from({length:n},()=>Array(n).fill(-1));let u=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=w[u++];
  for(let d=-1;d<nc;d++){
   if(nc-(d>=0)>k)continue;
   const cs=[];for(let i=0;i<n;i++){let C=cs.find(x=>D[x[0]][i]===d);if(C)C.push(i);else cs.push([i]);}
   if(cs.length>q||cs.some(c=>c.length>(allowTriangle?3:2)))continue;
   const pos=new Map(cs.flatMap((x,j)=>x.map(a=>[a,j])));
   let ok=true;for(let i=0;i<n;i++)for(let j=0;j<i;j++)if((pos.get(i)===pos.get(j))!==(D[i][j]===d))ok=false;
   if(!ok)continue;const cross=cs.reduce((v,C)=>v+C.length*(n-C.length),0)/2;if(cross<=k*n)continue;
   good.push({n,k,idx,diameterLabel:d,classes:cs.map(c=>c.length),cross});
  }
 });return good;
}
function square(w,n){let D=Array.from({length:n},()=>Array(n)),k=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=+w[k++];for(let a=0;a<n;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++)for(const [y,z,t] of [[b,c,d],[c,b,d],[d,b,c]])if(D[a][y]===D[z][t]&&D[a][z]===D[a][t]&&D[a][z]===D[y][z]&&D[a][z]===D[y][t])return[a,y,z,t];return null}
const small=read("../small-residue-palettes/small-rows.json"),medium=read("../../../certificates/small-palette/public-282-embedding-frequency-replay.json").rows,big=fs.readFileSync(new URL("../../../certificates/small-palette/small-physical-spectra.jsonl",here),"utf8").trim().split("\n").map(JSON.parse);
const catalogue=(n)=>n<=10?small[n]:n<=13?medium.filter(x=>x.n===n).map((x,i)=>[i,x.labelled_upper_triangle]):big.filter(x=>x.n===n).map((x,i)=>[i,x.lex_word]);
const subs=[];for(let k=2;k<=5;k++)for(let n=2*k+2;n<=14;n++){
 const rows=catalogue(n),w=rows.map(u=>u[1]);for(const r of allowedParent(w,n,k,7,false)){
 if(n>=11&&r.diameterLabel>=0&&r.diameterLabel!==Math.max(...[...w[r.idx]].map(Number)))continue;
 r.idx=rows[r.idx][0];subs.push(r);}
}
assert.deepEqual(subs,read("matching-surplus.json"));
for(let k=2;k<=3;k++)for(let n=2*k+2;n<=9;n++){
 const v=allowedParent(catalogue(n).map(x=>x[1]),n,k,7,true).filter(x=>x.classes.every(c=>c!==2)&&x.classes.filter(c=>c===3).length<=1);
 assert.equal(v.length,0);
}
const checked=[];
for(const r of subs){const w=catalogue(r.n).find(([id])=>id===r.idx)[1];
 const sq=square(w,r.n);if(sq){checked.push([r.k,r.n,r.idx,"square",sq]);continue;}
 if(r.k===2){
  assert([2,0].includes(r.idx));const D=Array.from({length:r.n},()=>Array(r.n));let a=0;for(let i=0;i<r.n;i++)for(let j=i+1;j<r.n;j++)D[i][j]=D[j][i]=+w[a++];
  assert(D[0].slice(1).every(x=>x===0));const v=new Set([1]);for(let t=0;t<r.n;t++)for(let i=1;i<r.n;i++)for(const j of v)if(D[i][j]===0)v.add(i);assert.equal(v.size,r.n-1);checked.push([r.k,r.n,r.idx,"hexagon"]);continue;}
 assert((r.k===3&&r.idx===741)||(r.k===4&&[6,77,157,189].includes(r.idx)));
 const input=read("rational-palette-inputs.json")[r.n+"/"+r.idx];const numbers=input.map(s=>{const [a,b="1"]=s.split("/");return [BigInt(a),BigInt(b)]});
 const minimum=numbers.reduce((x,y)=>x[0]*y[1]<=y[0]*x[1]?x:y);
 const normal=numbers.map(([a,b])=>{const u=a*minimum[1],v=b*minimum[0];assert.equal(u%v,0n);return Number(u/v)}).sort((a,b)=>a-b);
 assert.deepEqual(normal,r.k===3?[1,3,4,7]:[1,3,4,7,9]);checked.push([r.k,r.n,r.idx,"rational"]);
}
function gram(r,a,b,c){const d=2*r,x=d-a,y=d-b,z=d-c;return d**3+2*x*y*z-d*(x*x+y*y+z*z);}
for(const [P,r,s] of [[[1,3,4],3,4],[[1,3,4,7],3,4],[[1,3,4,7,9],4,9]])for(const h of [r,s])for(const a of P)for(const b of P)for(const c of P)assert.notEqual(gram(h,a,b,c),0);
console.log(JSON.stringify({matching:subs.length,withTriple:0,checked}));

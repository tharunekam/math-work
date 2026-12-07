// Classify K14 one-factorizations with an element of order seven and their order-three subgroups.
const id=Array.from({length:14},(_,i)=>i);
const all=(n)=>Array.from({length:n},(_,i)=>i);
const canon=xs=>xs.map(e=>[...e].sort((a,b)=>a-b).join(',')).sort().join(';');
const compose=(a,b)=>b.map(i=>a[i]);
function inverse(a){const b=[];a.forEach((v,i)=>b[v]=i);return b;}
function match(xs){if(!xs.length)return [[]];const [v,...rem]=xs;return rem.flatMap(w=>match(rem.filter(x=>x!==w)).map(t=>[[v,w],...t]));}
const starters=match([1,2,3,4,5,6]).filter(m=>new Set(m.map(([a,b])=>Math.min(b-a,7+a-b))).size===3);
function table(a,b){
 const factors=[];
 for(let d=1;d<7;d++)factors.push(all(7).map(x=>[x,7+(x+d)%7]));
 for(let x=0;x<7;x++)factors.push([[x,x+7],...a.map(e=>e.map(v=>(v+x)%7)),...b.map(e=>e.map(v=>7+(v+x)%7))]);
 const color=all(14).map(()=>[]),partner=all(14).map(()=>[]);
 factors.forEach((edges,k)=>{for(const [v,w] of edges){if(color[v][w]!==undefined)throw Error('repeated edge');color[v][w]=color[w][v]=k;partner[v][k]=w;partner[w][k]=v;}});
 return {factors,color,partner};
}
function isoms(A,B,first=false){
 const results=[];
 function close(f){
  const g=Array(13).fill(-1),used=new Set(f.filter(i=>i!==-1));
  let changed=true;while(changed){
   changed=false;
   for(let i=0;i<14;i++)if(f[i]!==-1)for(let j=0;j<i;j++)if(f[j]!==-1){
    let c=A.color[i][j],v=B.color[f[i]][f[j]];
    if(g[c]===-1){if(g.includes(v))return;g[c]=v;changed=true;}else if(g[c]!==v)return;
   }
   for(let i=0;i<14;i++)if(f[i]!==-1)for(let c=0;c<13;c++)if(g[c]!==-1){
    let j=A.partner[i][c],v=B.partner[f[i]][g[c]];
    if(f[j]===-1){if(used.has(v))return;used.add(v);f[j]=v;changed=true;}else if(f[j]!==v)return;
   }
  }
  const j=f.indexOf(-1);if(j===-1){results.push(f);return;}
  for(let v=0;v<14;v++)if(!used.has(v)){const h=[...f];h[j]=v;close(h);if(first&&results.length)return;}
 }
 close(Array(14).fill(-1));return results;
}
const models=[];
for(const [i,a] of starters.entries())for(const [j,b] of starters.entries()){
 const T=table(a,b);
 let found=models.find(m=>isoms(T,m.table,true).length);
 if(found){found.starters.push([i,j]);continue;}
 const aut=isoms(T,T),seen=new Set(),cases=[];
 for(const p of aut){
  const p2=compose(p,p);
  if(p.join()===id.join()||compose(p,p2).join()!==id.join()||p.filter((v,i)=>v===i).length!==2||seen.has(p.join()))continue;
  const orbit=new Set();
  for(const h of aut){const ih=inverse(h);for(const t of [p,p2])orbit.add(compose(compose(h,t),ih).join());}
  for(const s of orbit)seen.add(s);
  cases.push({generator:p,subgroups:orbit.size/2});
 }
 models.push({starters:[[i,j]],table:T,order:aut.length,classes:cases});
}
const report=models.map(({starters,order,classes,table})=>({starters,order,classes,factors:table.factors}));
if(typeof process!=='undefined')process.stdout.write(JSON.stringify(report,null,2)+'\n');

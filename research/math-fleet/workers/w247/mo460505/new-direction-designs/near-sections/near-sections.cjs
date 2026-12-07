function physicalDesignTables(h,a4,v4){
 const ids=Array.from({length:66},(_,i)=>i),key=a=>[...a].sort((x,y)=>x-y).join();
 function develop(bases,G){const result=new Map();for(const p of G)for(const b of bases){const row=b.map(x=>p[x]).sort((x,y)=>x-y);result.set(key(row),row);}return {blocks:[...result.values()],group:G};}
 function closure(gens){let G=[ids],seen=new Set([ids.join()]);for(let j=0;j<G.length;j++)for(const p of gens){const q=G[j].map(x=>p[x]);if(!seen.has(q.join())){G.push(q);seen.add(q.join());}}return G;}
 const zg=Array.from({length:13},(_,t)=>ids.map(x=>x===0?0:1+13*Math.floor((x-1)/13)+((x-1+t)%13)));
 const bg=Array.from({length:20},(_,t)=>ids.map(x=>x<60?20*Math.floor(x/20)+10*((Math.floor((x%20)/10)+Math.floor(t/10))%2)+(x%10+t)%10:x===65?65:60+(x-60+t)%5));
 return [...h.zagreb.map(b=>develop(b,zg)),develop(h.bhr,bg),{blocks:a4.blocks,group:closure(a4.generators)},{blocks:v4.blocks,group:closure(v4.generators)}];
}
function quadrangles(D){
 const B=D.blocks,G=D.group,nb=B.length,owner=Array.from({length:66},()=>new Int16Array(66).fill(-1)),inter=Array.from({length:nb},()=>new Int16Array(nb).fill(-1));
 const at=Array.from({length:66},()=>[]);
 for(let i=0;i<nb;i++){for(const x of B[i])at[x].push(i);for(const x of B[i])for(const y of B[i])if(x!==y){if(owner[x][y]!==-1)throw Error('pair overlap');owner[x][y]=i;}}
 for(const [x,bs] of at.entries())for(const b of bs)for(const c of bs)if(b!==c)inter[b][c]=x;
 const by=new Map(B.map((r,i)=>[[...r].sort((a,b)=>a-b).join(),i]));
 const act=G.map(p=>B.map(row=>by.get(row.map(x=>p[x]).sort((a,b)=>a-b).join())));
 const tag=(a,b,c,d)=>a+nb*(b+nb*(c+nb*d));
 const reps=[],seen=new Set();let total=0;
 for(let d=0;d<nb;d++)for(let c=0;c<d;c++){
  const cd=inter[c][d];if(cd<0)continue;
  for(let b=0;b<c;b++){const bc=inter[b][c],bd=inter[b][d];if(bc<0||bd<0||bc===bd)continue;
   for(let a=0;a<b;a++){
    const ab=inter[a][b],ac=inter[a][c],ad=inter[a][d];if(ab<0||ac<0||ad<0||ab===ac||ab===ad||ac===ad)continue;
    total++;const id=tag(a,b,c,d);if(seen.has(id))continue;
    const row=[a,b,c,d];for(const p of act){const q=row.map(i=>p[i]).sort((x,y)=>x-y);seen.add(tag(...q));}reps.push(row);
   }
  }
 }
 if(total!==seen.size)throw Error('quadrangle orbit mismatch');
 return {B,owner,inter,reps,total};
}
function partialSearch(Q,D,lo=0,hi=Infinity) {
 const {B,owner,inter,reps}=Q,{anchor,T}=D,order=anchor.assigned,rank=Array(13);
 order.forEach((v,i)=>rank[v]=i);
 const slots=anchor.pairs.map(p=>p.map(e=>e.map(v=>rank[v])));
 const perms=a=>a.length?a.flatMap(x=>perms(a.filter(y=>y!==x)).map(b=>[x,...b])):[[]];
 const rolePerm=perms([0,1,2,3]);
 const img=new Int16Array(13).fill(-1),count=Array(8).fill(0),hits=new Map();
 function expand(depth){
  count[depth-6]++;if(depth===13){const row=[...img].sort((a,b)=>a-b);hits.set(row.join(),row);return;}
  const constraints=slots[depth-6],[a,b]=constraints[0],owner0=owner[img[a]][img[b]];
  const cand=constraints.length===1?B[owner0]:[inter[owner0][owner[img[constraints[1][0]]][img[constraints[1][1]]]]];
  outer:for(const x of cand){
   if(x<0)continue;for(let i=0;i<depth;i++)if(img[i]===x)continue outer;
   for(const [u,v] of constraints)if(owner[x][img[u]]!==owner[img[v]][img[u]])continue outer;
   for(let i=0;i<depth;i++){const l=owner[x][img[i]];for(let j=0;j<i;j++)if(owner[img[i]][img[j]]===l&&T[order[i]][order[j]]!==order[depth])continue outer;}
   img[depth]=x;expand(depth+1);img[depth]=-1;
  }
 }
 for(const quad of reps.slice(lo,hi))for(const sigma of rolePerm){let k=0;
  for(let u=0;u<4;u++)for(let v=0;v<u;v++)img[k++]=inter[quad[sigma[u]]][quad[sigma[v]]];
  expand(6);
 }
 return {count,hits:[...hits.values()]};
}
function templateActions(lines){
 const T=Array.from({length:13},(_,x)=>Array.from({length:13},(_,y)=>x===y?x:255));
 for(const [a,b,c] of lines){T[a][b]=T[b][a]=c;T[a][c]=T[c][a]=b;T[b][c]=T[c][b]=a;}
 const autos=[];
 for(let u=0;u<13;u++)for(let v=0;v<13;v++)for(let w=0;w<13;w++){
  if(new Set([u,v,w]).size!==3)continue;const p=Array(13).fill(255);p[0]=u;p[1]=v;p[3]=w;let good=true,change=true;
  while(change&&good){change=false;for(let a=0;a<13&&good;a++)if(p[a]!==255)for(let b=0;b<13&&good;b++)if(p[b]!==255){
   const c=T[a][b],d=T[p[a]][p[b]];if(p[c]===255){if(p.includes(d))good=false;else{p[c]=d;change=true;}}else if(p[c]!==d)good=false;}}
  if(good){if(p.includes(255))throw Error('nongenerating');autos.push(p);}
 }
 return autos;
}
function deletedTemplates(S){
 const key=row=>[...row].sort((a,b)=>a-b).join();
 const G=templateActions(S),seen=new Set(),out=[];
 for(const [i,l] of S.entries()){if(seen.has(key(l)))continue;
  const orbit=new Set(G.map(p=>key(l.map(x=>p[x]))));for(const k of orbit)seen.add(k);
  const lines=S.filter((_,j)=>j!==i),T=Array.from({length:13},()=>Array(13).fill(255)),pas=[];
  for(const [a,b,c] of lines){T[a][b]=T[b][a]=c;T[a][c]=T[c][a]=b;T[b][c]=T[c][b]=a;}
  for(let a=0;a<25;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
   const q=[lines[a],lines[b],lines[c],lines[d]],all=[...new Set(q.flat())];if(all.length!==6||all.some(x=>q.filter(v=>v.includes(x)).length!==2))continue;
   const labels=[];for(let u=0;u<4;u++)for(let v=0;v<u;v++)labels.push(q[u].find(x=>q[v].includes(x)));
   let assigned=[...labels],decisions=[],pairs=[];
   for(let t=0;t<7;t++){
    let best=-1,picked=[];for(let x=0;x<13;x++)if(!assigned.includes(x)){
     let match=[];for(let h=0;h<assigned.length;h++)for(let k=0;k<h;k++)if(T[assigned[h]][assigned[k]]===x)match.push([assigned[h],assigned[k]]);
     if(best===-1||match.length>picked.length){best=x;picked=match;}
    }
    assigned.push(best);decisions.push(picked.length);pairs.push(picked);
   }
   pas.push({labels,assigned,decisions,pairs});
  }
  pas.sort((a,b)=>{for(let j=0;j<7;j++)if(a.decisions[j]!==b.decisions[j])return b.decisions[j]-a.decisions[j];return 0});
  out.push({hole:l,orbit:orbit.size,lines,T,anchor:pas[0]});
 }
 return out;
}

const fs=require('node:fs'),path=require('node:path');
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
const systems=JSON.parse(fs.readFileSync(path.join(__dirname,'../../disjoint-plane-walks/local-lines.mjs'),'utf8').match(/const designs=(.*)/)[1]);
const designs=physicalDesignTables(read('../../direction-design-reconstruction/historical-bases.json'),read('../direction-design-1.json'),read('../klein-four-design.json'));
const templates=systems.map(deletedTemplates),ref=read('near25.json');
for(const [d,input]of designs.entries()){
 if(process.argv[2]!==undefined&&String(d)!==process.argv[2])continue;
 const expected=ref[d],q=quadrangles(input);
 if(q.total!==expected.total||q.reps.length!==expected.orbits)throw Error('quadrangle counts');
 for(const [t,group] of templates.entries())for(const [i,temp] of group.entries()){
  const r=partialSearch(q,temp),previous=expected.rows.find(o=>o.t===t&&o.i===i);
  if(JSON.stringify(r.count)!==JSON.stringify(previous.count)||r.hits.length)throw Error('embedding results');
 }
 const z=expected.witness22,n=Array(7).fill(0);for(const row of input.blocks)n[row.filter(x=>z.includes(x)).length]++;
 if(z.length!==13||new Set(z).size!==13||n[3]!==22||n.slice(4).some(Boolean)||n.join()!==expected.profile.join())throw Error('22-secant witness');
 console.log(d,expected.name,q.total,q.reps.length,10,'zero embeddings; witness',n[3]);
}
for(const group of templates){
 const temp=group[0],B=[...temp.lines,...temp.hole.map((x,i)=>[x,temp.hole[(i+1)%3]])];
 const owner=Array.from({length:66},()=>new Int16Array(66).fill(-1));for(const [i,row]of B.entries())for(const x of row)for(const y of row)if(x!==y)owner[x][y]=i;
 const inter=B.map((r,i)=>B.map((s,j)=>i===j?-1:r.find(v=>s.includes(v))??-1)),labels=temp.anchor.labels;
 const quad=[[0,1,3],[0,2,4],[1,2,5],[3,4,5]].map(x=>B.findIndex(b=>x.every(i=>b.includes(labels[i]))));
 const report=partialSearch({B,owner,inter,reps:[quad]},temp);
 if(!report.hits.some(x=>x.join()==='0,1,2,3,4,5,6,7,8,9,10,11,12'))throw Error('positive control');
}

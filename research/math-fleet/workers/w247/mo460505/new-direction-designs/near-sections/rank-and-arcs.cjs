function physicalDesignTables(h,a4,v4){
 const ids=Array.from({length:66},(_,i)=>i),key=a=>[...a].sort((x,y)=>x-y).join();
 function develop(bases,G){const result=new Map();for(const p of G)for(const b of bases){const row=b.map(x=>p[x]).sort((x,y)=>x-y);result.set(key(row),row);}return {blocks:[...result.values()],group:G};}
 function closure(gens){let G=[ids],seen=new Set([ids.join()]);for(let j=0;j<G.length;j++)for(const p of gens){const q=G[j].map(x=>p[x]);if(!seen.has(q.join())){G.push(q);seen.add(q.join());}}return G;}
 const zg=Array.from({length:13},(_,t)=>ids.map(x=>x===0?0:1+13*Math.floor((x-1)/13)+((x-1+t)%13)));
 const bg=Array.from({length:20},(_,t)=>ids.map(x=>x<60?20*Math.floor(x/20)+10*((Math.floor((x%20)/10)+Math.floor(t/10))%2)+(x%10+t)%10:x===65?65:60+(x-60+t)%5));
 return [...h.zagreb.map(b=>develop(b,zg)),develop(h.bhr,bg),{blocks:a4.blocks,group:closure(a4.generators)},{blocks:v4.blocks,group:closure(v4.generators)}];
}
function nullspace(rows,cols,p){
 const A=rows.map(r=>Array.from({length:cols},(_,i)=>Number(r.includes(i)))),piv=[];
 for(let c=0,r=0;c<cols;c++){let k=r;while(k<A.length&&!A[k][c])k++;if(k===A.length)continue;
  [A[r],A[k]]=[A[k],A[r]];const scale=A[r][c];for(let j=c;j<cols;j++)A[r][j]=A[r][j]*scale%p;
  for(let i=0;i<A.length;i++)if(i!==r&&A[i][c]){const a=A[i][c];for(let j=c;j<cols;j++)A[i][j]=(A[i][j]+p*p-a*A[r][j])%p;}
  piv.push(c);r++;
 }
 return Array.from({length:cols},(_,i)=>i).filter(f=>!piv.includes(f)).map(f=>{const x=Array(cols).fill(0);x[f]=1;piv.forEach((c,i)=>x[c]=(p-A[i][f])%p);return x;});
}
function censusArcRanks(des){
 const group=des.blocks,K=nullspace(group,66,3),rows=[],v=new Int8Array(66);
 function visit(level){
  if(level<K.length){for(let i=0;i<3;i++){visit(level+1);for(let j=0;j<66;j++)v[j]=(v[j]+K[level][j])%3;}return;}
  const A=[];for(let j=0;j<66;j++){if(v[j]===2)return;if(v[j])A.push(j);}if(A.length!==27)return;
  const T=group.map(b=>b.filter(z=>v[z]===1).map(x=>A.indexOf(x))).filter(q=>q.length);
  if(T.length!==117||T.some(q=>q.length!==3))throw Error('invalid maximal arc');
  rows.push({arc:A,binary_rank:27-nullspace(T,27,2).length,ternary_rank:27-nullspace(T,27,3).length});
 }
 visit(0);return rows;
}
function subsetLineHistogram(design,arc){
 const pos=new Map(arc.map((p,i)=>[p,i])),T=design.blocks.map(row=>row.filter(x=>pos.has(x)).map(x=>pos.get(x))).filter(row=>row.length);
 const vector=nullspace(T,27,3).find(v=>new Set(v).size===3);if(!vector)throw Error('no ternary split');
 const groups=[0,1,2].map(c=>vector.map((v,i)=>v===c?i:-1).filter(x=>x>=0));
 if(groups.some(q=>q.length!==9))throw Error('wrong fibre size');
 const idx=new Int8Array(27);for(const q of groups)q.forEach((v,i)=>idx[v]=i);
 const local=[[],[],[]],latin=Array.from({length:9},()=>new Int8Array(9).fill(-1));
 for(const r of T){if(vector[r[0]]===vector[r[1]]){local[vector[r[0]]].push(r.reduce((m,v)=>m|(1<<idx[v]),0));continue;}
  const s=r.slice().sort((a,b)=>vector[a]-vector[b]);latin[idx[s[0]]][idx[s[1]]]=idx[s[2]];}
 if(local.some(q=>q.length!==12)||latin.some(q=>q.includes(-1)))throw Error('incomplete ternary decomposition');
 const bits=Array.from({length:512},(_,m)=>Array.from({length:9},(_,i)=>i).filter(i=>m>>i&1)),by=Array.from({length:10},()=>[]);
 bits.forEach((r,m)=>by[r.length].push(m));const indoor=local.map(q=>Int8Array.from(bits.map((_,m)=>q.filter(v=>(v&m)===v).length)));
 const hist=Array(27).fill(0);let best=-1,witness=[];
 for(let a=0;a<512;a++)for(let b=0;b<512;b++){
  const k=13-bits[a].length-bits[b].length;if(k<0||k>9)continue;
  const w=new Int8Array(9);for(const i of bits[a])for(const j of bits[b])w[latin[i][j]]++;
  const lo=new Int8Array(16),hi=new Int8Array(32);for(let m=1;m<16;m++)lo[m]=lo[m&(m-1)]+w[31-Math.clz32(m&-m)];for(let m=1;m<32;m++)hi[m]=hi[m&(m-1)]+w[4+31-Math.clz32(m&-m)];
  const s=indoor[0][a]+indoor[1][b];for(const c of by[k]){const n=s+indoor[2][c]+lo[c&15]+hi[c>>>4];hist[n]++;if(n>best){best=n;witness=[a,b,c].flatMap((m,j)=>bits[m].map(i=>arc[groups[j][i]])).sort((x,y)=>x-y);}}
 }
 if(hist.reduce((s,x)=>s+x,0)!==20058300)throw Error('not every 13-set');
 return {hist,best,witness};
}

const fs=require('node:fs'),path=require('node:path'),read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const ds=physicalDesignTables(read('../../direction-design-reconstruction/historical-bases.json'),read('../direction-design-1.json'),read('../klein-four-design.json'));
const expected=read('rank-and-arc-data.json'),arcs=ds.map(censusArcRanks);
if(JSON.stringify(arcs)!==JSON.stringify(expected.coset_rank_and_arc_tables))throw Error('arc rank');
for(let i=0;i<3;i++){const a=arcs[i][0].arc,images=new Set(ds[i].group.map(p=>a.map(x=>p[x]).sort((a,b)=>a-b).join()));
 if(images.size!==13||arcs[i].some(r=>!images.has(r.arc.join())))throw Error('arc orbit');
 const r=subsetLineHistogram(ds[i],a);if(JSON.stringify(r)!==JSON.stringify(expected.thirteen_point_subsets[i]))throw Error('extremal distribution');console.log(i,r.best,r.hist[r.best]);}

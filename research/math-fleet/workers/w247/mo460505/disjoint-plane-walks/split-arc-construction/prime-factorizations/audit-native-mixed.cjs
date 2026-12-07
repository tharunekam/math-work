function materializePencils(model,section,orbits,picked){
 const pair=(a,b)=>Math.min(a,b)*66+Math.max(a,b),S=section.map(s=>Array.from({length:13},(_,i)=>i).filter(i=>s>>i&1));
 const classes=picked.flatMap(i=>orbits[i]),T=[...S,...model.factors.flatMap((row,c)=>row.map(([a,b])=>[c,13+a,13+b]))];
 const blocks=T.map((tri,i)=>[...tri,...classes.flatMap((c,e)=>c.includes(i)?[27+e]:[])]);
 const covered=new Set();for(const b of blocks){if(b.length!==6||new Set(b).size!==6)throw Error('bad mixed block');
  for(let i=0;i<6;i++)for(let j=0;j<i;j++){const e=pair(b[i],b[j]);if(covered.has(e))throw Error('pair repeated');covered.add(e);}
 }
 const E=[],adj=Array.from({length:39},()=>new Uint8Array(39)),byEdge=new Map();
 for(let i=0;i<39;i++)for(let j=0;j<i;j++)if(!covered.has(pair(i+27,j+27))){adj[i][j]=adj[j][i]=1;byEdge.set(pair(i,j),E.length);E.push([j,i]);}
 if(E.length!==390||adj.some(row=>row.reduce((a,b)=>a+b,0)!==20))throw Error('wrong exterior leave');
 const cliques=[];function enumerate(s,rest,k){if(!k){cliques.push(s);return;}
  for(let i=0;i+k<=rest.length;i++){const x=rest[i];enumerate([...s,x],rest.slice(i+1).filter(y=>adj[x][y]),k-1);}}enumerate([],Array.from({length:39},(_,i)=>i),6);
 const sets=cliques.map(row=>{let m=0n;for(let i=0;i<6;i++)for(let j=0;j<i;j++)m|=1n<<BigInt(byEdge.get(pair(row[i],row[j])));return m;});
 const incidence=E.map(([x,y])=>cliques.map((row,i)=>row.includes(x)&&row.includes(y)?i:-1).filter(i=>i>=0));
 let full=null,nodes=0;function decide(left,chosen){nodes++;if(!left){full=[...chosen];return;}let best=null;
  for(let i=0;i<390;i++)if(left>>BigInt(i)&1n){const r=incidence[i].filter(s=>(sets[s]&left)===sets[s]);if(!r.length)return;if(!best||r.length<best.length)best=r;}
  for(const j of best){decide(left^sets[j],[...chosen,j]);if(full)return;}}
 decide((1n<<390n)-1n,[]);
 return {S,T,classes,blocks,cliques,full,nodes,edge_histogram:incidence.reduce((a,z)=>(a[z.length]=(a[z.length]??0)+1,a),{})};
}

const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const {isoms,factorTables}=require('./factorizations.cjs');
const {makeFrames}=require('./relative-markings.cjs');
const {prepareFactorization,pencilOrbits}=require('../order-three-factorizations/pencil-orbits.cjs');
const [source,log,outdir]=process.argv.slice(2);
const data=JSON.parse(fs.readFileSync(source,'utf8'));
const rows=(data.models??data).filter(m=>m.generator||m.classes?.length).map(m=>({table:factorTables(m.factors),classes:m.classes??[{generator:m.generator}]}));
const local=JSON.parse(fs.readFileSync(path.join(__dirname,'../../local-lines.mjs'),'utf8').match(/const designs=(.*)/)[1]);
const frames=makeFrames(rows,local,isoms),expected=[];
for(const m of frames)for(let i=0;i<m.sections.length;i++)expected.push(10000*m.model+i);
const binary=fs.readFileSync(log),results=[],found=new Map(),reports=[];
for(const row of binary.toString('utf8').trim().split('\n')){const [tag,...rest]=row.split(' '),n=rest.map(Number);
 if(tag==='result'){if(n.length!==5||n.some(v=>!Number.isSafeInteger(v)||v<0))throw Error('bad result');results.push(n);}
 else if(tag==='solution'){if(n.length!==14||new Set(n.slice(1)).size!==13)throw Error('bad native solution');
 if(!found.has(n[0]))found.set(n[0],[]);found.get(n[0]).push(n.slice(1));}
 else throw Error('unexpected native output');
}
if(results.length!==expected.length)throw Error('partial native report '+results.length+'/'+expected.length);
fs.mkdirSync(outdir,{recursive:true});const modelSummary=frames.map(m=>({model:m.model,markings:m.sections.length,candidates:0,visits:0,cutoffs:0,mixed:0,completable:0}));
const prep=new Map();
for(let i=0;i<results.length;i++){
 const [id,n,visits,cut,ct]=results[i],m=frames[Math.floor(id/10000)],j=id%10000;
 if(id!==expected[i]||!visits||cut!==0||(found.get(id)?.length??0)!==ct)throw Error('incomplete or inconsistent result '+id);
 const s=modelSummary[m.model];s.candidates+=n;s.visits+=visits;s.mixed+=ct;
 if(ct){
  if(!prep.has(m.model))prep.set(m.model,prepareFactorization(m.factors));
  const {orbits}=pencilOrbits(prep.get(m.model),m.sections[j][1]);if(orbits.length!==n)throw Error('candidate stream mismatch '+id);
  for(const [num,selected] of found.get(id).entries()){
   if(selected.some(k=>k<0||k>=orbits.length))throw Error('selected orbit out of range');
   const r=materializePencils(m,m.sections[j][1],orbits,selected);if(r.full){s.completable++;
    const all=r.blocks.concat(r.full.map(k=>r.cliques[k].map(x=>x+27))),pairs=new Set();
    for(const b of all)for(let u=0;u<6;u++)for(let v=0;v<u;v++){const k=Math.min(b[u],b[v])*66+Math.max(b[u],b[v]);if(pairs.has(k))throw Error('invalid 143-block table');pairs.add(k);}
    if(all.length!==143||pairs.size!==2145)throw Error('full completion count');r.full_blocks=all;
   }
   const filename='mixed-'+id+'-'+num+'.json';
   fs.writeFileSync(path.join(outdir,filename),JSON.stringify({id,selected,...r})+'\n');
   reports.push({id,number:num,cliques:r.cliques.length,completion_nodes:r.nodes,full:!!r.full,filename});
  }
 }
}
const summary={relative_markings:expected.length,sha256:crypto.createHash('sha256').update(binary).digest('hex'),modelSummary,positive:reports};
fs.writeFileSync(path.join(outdir,'summary.json'),JSON.stringify(summary,null,2)+'\n');
console.log(JSON.stringify({relative_markings:expected.length,models:frames.length,positive:reports.map(x=>[x.id,x.cliques,x.full]),visits:modelSummary.reduce((a,r)=>a+r.visits,0)}));

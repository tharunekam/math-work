const fs=require('node:fs'),path=require('node:path');
const {isoms,factorTables}=require('../prime-factorizations/factorizations.cjs');
const {prepareFactorization,pencilOrbits}=require('./pencil-orbits.cjs');
// Make every relative STS13 marking for the four seven-symmetric factorization types.
function makeFrames(models,systems,isoms) {
 const ids=n=>Array.from({length:n},(_,i)=>i);
 const g=ids(14).map(x=>x===13?13:3*x%13);
 const perms=arr=>arr.length?arr.flatMap(x=>perms(arr.filter(y=>x!==y)).map(p=>[x,...p])):[[]];
 const key=xs=>xs.map(e=>[...e].sort((a,b)=>a-b).join(',')).sort().join(';');
 const mask=xs=>xs.reduce((a,i)=>a|(1<<i),0);
 function cycles(p){
  let seen=new Set(),out=[];for(let i=0;i<p.length;i++)if(!seen.has(i)){let l=[],x=i;while(!seen.has(x)){seen.add(x);l.push(x);x=p[x]}out.push(l);}
  return out;
 }
 function autos(S){
  const T=ids(13).map(i=>ids(13).map(j=>i===j?i:-1));
  for(const [a,b,c] of S) for(const [x,y,z] of [[a,b,c],[a,c,b],[b,c,a]])T[x][y]=T[y][x]=z;
  const out=[];
  for(let u=0;u<13;u++)for(let v=0;v<13;v++)for(let w=0;w<13;w++){
   if(new Set([u,v,w]).size!==3)continue;
   const f=Array(13).fill(-1);f[0]=u;f[1]=v;f[3]=w;
   let good=true,change=true;while(good&&change){change=false;for(let a=0;a<13&&good;a++)if(f[a]!==-1)for(let b=0;b<13&&good;b++)if(f[b]!==-1){
    const x=T[a][b],y=T[f[a]][f[b]];
    if(f[x]===-1){if(f.includes(y))good=false;else{f[x]=y;change=true;}}else if(f[x]!==y)good=false;
   }}
   if(good){if(f.includes(-1))throw Error('generators');out.push(f);}
  }
  return out;
 }
 const destinations=cycles(g.slice(0,13)).filter(c=>c.length===3);
 const rank=new Int16Array(8192);let rankNumber=0;for(let a=0;a<13;a++)for(let b=a+1;b<13;b++)for(let c=b+1;c<13;c++)rank[(1<<a)|(1<<b)|(1<<c)]=rankNumber++;
 const byLine=(a,b)=>rank[a]-rank[b];const bySection=(a,b)=>{for(let j=0;j<26;j++)if(a[j]!==b[j])return byLine(a[j],b[j]);return 0;};
 const labeled=new Map();
 for(const [kind,S] of systems.entries()){
  for(const p of autos(S)){
   const cs=cycles(p),fs=cs.filter(a=>a.length===1),ms=cs.filter(a=>a.length===3);
   if(fs.length!==1||ms.length!==4)continue;
   for(const dsts of perms(destinations))for(let phases=0;phases<81;phases++){
    let phase=phases,h=Array(13).fill(-1);h[fs[0][0]]=0;
    for(let i=0;i<4;i++){
     for(let j=0;j<3;j++)h[ms[i][j]]=dsts[i][(j+phase%3)%3];
     phase=Math.floor(phase/3);
    }
    const image=S.map(s=>mask(s.map(x=>h[x]))).sort(byLine);
    labeled.set(image.join(','),[kind,image]);
   }
  }
 }
 if(labeled.size!==1944)throw Error('label count');
 const normalized=[];
 for(const [m,model] of models.entries()){
  const F=model.table, t=model.classes[0].generator;
  const fixed=ids(14).filter(x=>t[x]===x),f=F.color[fixed[0]][fixed[1]],h=Array(14).fill(-1);
  h[fixed[0]]=0;h[fixed[1]]=13;
  for(const target of [1,2]){
   let x=h.indexOf(-1),v=target;
   if(x<0)throw Error('cycles');
   for(let j=0;j<3;j++){
    h[x]=v;h[F.partner[x][f]]=(13-v)%13;x=t[x];v=g[v];
   }
  }
  if(new Set(h).size!==14||h.some((v,i)=>h[t[i]]!==g[v]))throw Error('coordinate map');
  const factors=F.factors.map(row=>row.map(e=>e.map(x=>h[x]).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1])).sort((a,b)=>a.find(e=>e[1]===13)[0]-b.find(e=>e[1]===13)[0]);
  const colors=Object.fromEntries(factors.map((row,c)=>[key(row),c]));
  const colorActions=[];
  for(const a of isoms(F,F)){
   const normal=[t,t.map(x=>t[x])].some(ti=>a.every((v,x)=>a[t[x]]===ti[v]));
   if(!normal)continue;
   const hm=ids(14).map(i=>h[a[h.indexOf(i)]]);
   colorActions.push(factors.map(row=>colors[key(row.map(e=>e.map(x=>hm[x])))]));
  }
  let seen=new Set(),sections=[];
  for(const [id,[kind,section]] of [...labeled.entries()].sort((a,b)=>bySection(a[1][1],b[1][1]))){
   if(seen.has(id))continue;sections.push([kind,section]);
   for(const act of colorActions){
    const image=section.map(l=>mask(ids(13).filter(x=>l>>x&1).map(x=>act[x]))).sort(byLine).join(',');
    if(!labeled.has(image))throw Error('normalizer');seen.add(image);
   }
  }
  normalized.push({model:m,factors,sections,normalizer:colorActions.length});
 }
 return normalized;
}
function perfectModels(log){
 const ranges=n=>Array.from({length:n},(_,i)=>i),g=x=>x===13?13:3*x%13;
 const encode=(a,b)=>14*Math.min(a,b)+Math.max(a,b),decode=e=>[Math.floor(e/14),e%14];
 const move=e=>encode(...decode(e).map(g));
 const fixed=Array.from(new Set([encode(0,13),...ranges(12).map(j=>encode(j+1,12-j))])).sort((a,b)=>a-b);
 const orbit=new Map();let n=0;
 for(let i=0;i<14;i++)for(let j=i+1;j<14;j++){let e=encode(i,j);if(fixed.includes(e)||orbit.has(e))continue;
  for(let h=0;h<3;h++){orbit.set(e,n);e=move(e);}n++;}
 if(n!==28)throw Error('edge orbits');
 const list=[];
 function cmp(a,b){for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;}
 function solve(left,mask,path){
  if(!left){const m=[...path].sort((a,b)=>a-b),t=m.map(move).sort((a,b)=>a-b),u=t.map(move).sort((a,b)=>a-b);
   if(cmp(m,t)<0&&cmp(m,u)<0)list.push([mask,m]);return;}
  const bit=left&-left,x=31-Math.clz32(bit);left^=bit;
  for(let v=left;v;v&=v-1){const b=v&-v,y=31-Math.clz32(b),e=encode(x,y),o=orbit.get(e);
   if(o===undefined||mask>>o&1)continue;path.push(e);solve(left^b,mask|(1<<o),path);path.pop();}
 }
 solve(16383,0,[]);list.sort(([u,a],[v,b])=>u-v||cmp(a,b));
 if(list.length!==17280)throw Error('moving matching count');
 const models=[];
 for(const s of log.split('\n').filter(x=>x.startsWith('model '))){
  const factors=[fixed.map(decode)];
  for(const i of s.split(' ').slice(1).map(Number)){
   let m=list[i][1];for(let j=0;j<3;j++){factors.push(m.map(decode));m=m.map(move).sort((a,b)=>a-b);}
  }
  models.push({table:factorTables(factors),classes:[{generator:ranges(14).map(g)}]});
 }
 return models;
}

const validModes=['frames','orbits','audit'];
if(!validModes.includes(process.argv[2]))throw Error('choose frames, orbits, or audit');
const mode=process.argv[2],lo=Number(process.argv[3]??0),hi=Number(process.argv[4]??169999);
const literal=fs.readFileSync(path.join(__dirname,'../../local-lines.mjs'),'utf8').match(/const designs=(.*)/)[1];
const models=perfectModels(fs.readFileSync(path.join(__dirname,'perfect.log'),'utf8'));
const frames=makeFrames(models,JSON.parse(literal),isoms);
for(const m of frames){
 if(mode==='frames'){
  fs.writeSync(1,m.model+' '+m.sections.length+'\n'+m.factors.map(row=>row.flat().join(' ')).join('\n')+'\n'+m.sections.map(([k,l])=>[k,...l].join(' ')).join('\n')+'\n');
  continue;
 }
 const prep=prepareFactorization(m.factors);
 for(const [k,[kind,l]] of m.sections.entries()){
  const id=10000*m.model+k;if(id<lo||id>hi)continue;
  const {orbits}=pencilOrbits(prep,l);
  if(mode==='audit')fs.writeSync(1,[id,kind,orbits.length].join(' ')+'\n');
  else fs.writeSync(1,id+' '+orbits.length+'\n'+orbits.map(o=>o.flat().join(' ')).join('\n')+'\n');
 }
}

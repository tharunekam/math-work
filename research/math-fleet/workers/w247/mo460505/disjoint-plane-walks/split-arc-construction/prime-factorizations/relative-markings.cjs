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
    const image=S.map(s=>mask(s.map(x=>h[x]))).sort((a,b)=>a-b);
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
  for(const [id,[kind,section]] of labeled){
   if(seen.has(id))continue;sections.push([kind,section]);
   for(const act of colorActions){
    const image=section.map(l=>mask(ids(13).filter(x=>l>>x&1).map(x=>act[x]))).sort((a,b)=>a-b).join(',');
    if(!labeled.has(image))throw Error('normalizer');seen.add(image);
   }
  }
  normalized.push({model:m,factors,sections,normalizer:colorActions.length});
 }
 return normalized;
}

module.exports={makeFrames};

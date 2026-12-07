export function balancePathWeights(tiles,options={}){
 const n=tiles.length,side=options.side??470,geom=buildContactDags(tiles,options),labels=Int16Array.from(tiles,t=>t[0]),orderLabels=Array.from(labels).sort((a,b)=>a-b),initial=Array.from(labels);
 const rot=Int8Array.from(tiles,t=>t[3]>t[4]?1:0),startRot=Array.from(rot);
 const weights=[new Float64Array(n),new Float64Array(n)],ends=[new Int16Array(n),new Int16Array(n)],prev=[new Int16Array(n),new Int16Array(n)],loc=[new Int16Array(n),new Int16Array(n)];
 const baseT=options.proximity??0.8;let rng=options.seed??9433,rand=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 let best=null,bestScore=Infinity,marks=[],full=0;const seen=new Set();
 function evaluate(){
  const extents=[],paths=[];let score=0;
  for(let d=0;d<2;d++){let maximum=0,last=0;const g=geom.ds[d],o=geom.order[d],v=ends[d];
   for(let j=0;j<n;j++){const u=o[j];let low=0,arg=-1;
    for(let h=g.starts[j];h<g.starts[j+1];h++){const z=g.p[h];if(v[z]>low){low=v[z];arg=z;}}
    prev[d][u]=arg;loc[d][u]=low;v[u]=low+labels[u]+(d?1-rot[u]:rot[u]);
    if(v[u]>maximum){maximum=v[u];last=u;}score+=Math.max(0,v[u]-side)**2;
   }
   extents.push(maximum);const p=[];for(let j=last;j>=0;j=prev[d][j])p.push(j);paths.push(p);
  }
  const ex=extents.map(x=>Math.max(0,x-side));score+=1000*Math.max(...ex)+25*(ex[0]*ex[0]+ex[1]*ex[1]);
  return{extents,paths,score};
 }
 for(let it=0;it<(options.iterations??10000);it++){
  const m=evaluate();
  if(m.score<bestScore){bestScore=m.score;best={extents:m.extents,board:tiles.map((_,i)=>[labels[i],loc[0][i],loc[1][i],labels[i]+rot[i],labels[i]+1-rot[i]])};marks.push([it,...m.extents,m.score]);}
  if(!m.score)break;
  if(it%50===0)seen.add(Array.from(labels).join(","));
  for(let d=0;d<2;d++){
   for(let i=0;i<n;i++)weights[d][i]*=options.decay??.998;
   const gap=m.extents[d]-side;
   if(gap>0)for(const i of m.paths[d])weights[d][i]+=(options.rate??.15)*(1+Math.sqrt(gap));
  }
  const eta=baseT*(.75+.5*rand()),jitter=options.jitter??.035,keys=initial.map((k,i)=>k-eta*(weights[0][i]+weights[1][i])+rand()*jitter);
  const slots=keys.map((_,i)=>i).sort((a,b)=>keys[a]-keys[b]||a-b);for(let j=0;j<n;j++){const i=slots[j];labels[i]=orderLabels[j];rot[i]=weights[0][i]-weights[1][i]<(startRot[i]?1:-1)*(options.orientationBias??2)+.1*(rand()-.5)?1:0;}
  if(it%2000===1999){full++;for(let i=0;i<n;i++){weights[0][i]*=.7;weights[1][i]*=.7;}}
 }
 return{best,marks,distinctSampled:seen.size,epochs:full};
}
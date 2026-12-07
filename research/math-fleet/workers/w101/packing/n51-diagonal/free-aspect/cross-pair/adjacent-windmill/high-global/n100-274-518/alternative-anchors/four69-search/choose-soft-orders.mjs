export function chooseSeparations(tiles,weights,rand,temperature=0) {
 const out=[[],[]];
 for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++){
  const a=tiles[i],b=tiles[j],opts=[];
  for(let d=0;d<2;d++){
   const forward=a[1+d]+a[3+d]-b[1+d],reverse=b[1+d]+b[3+d]-a[1+d];
   const gap=Math.min(forward,reverse),from=forward<=reverse?i:j,to=from===i?j:i;
   opts.push({d,gap,from,to});
  }
  let q=opts[0].gap<opts[1].gap?0:1;
  if(opts[0].gap<=0&&opts[1].gap<=0){q=rand()<.55?q:1-q;}
  else if(temperature>0){const other=1-q,difference=Math.max(0,opts[other].gap)-Math.max(0,opts[q].gap);
   if(rand()<.35*Math.exp(-difference/temperature))q=other;
  }
  const v=opts[q];out[q].push([v.from,v.to,weights[i][j]]);
 }
 return out;
}

export function softOrderWalk(side,input,cut,opt={}){
 let p=input.map(t=>t.slice()),bestTiles=p,best=Number.POSITIVE_INFINITY,n=p.length;
 let rng=opt.seed??1;const rand=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 const weights=Array.from({length:n},()=>new Int16Array(n).fill(1));let calls=0,marks=[];
 function actual(){let total=0;const hits=[];for(let i=0;i<n;i++)for(let j=0;j<i;j++){
   const a=p[i],b=p[j],w=Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1])),h=Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));
   if(w*h){total+=w*h;hits.push([i,j,w*h]);}
 }return{total,hits};}
 const initial=actual().total,start=Date.now();
 for(let it=0;it<(opt.iters??300)&&Date.now()-start<(opt.ms??10000);it++){
  const v=actual();if(v.total<best){best=v.total;bestTiles=p.map(r=>r.slice());marks.push([it,best,v.hits.length]);}if(!best)break;
  const temp=it%7===0?1+rand()*5:0;
  const orders=chooseSeparations(p,weights,rand,temp),old=p;
  for(let d=0;d<2;d++){const r=cut(side,p,d,{terms:orders[d],radius:it%11===0?35:8});p=r.tiles;calls++;}
  const q=actual();
  if(q.total<best){best=q.total;bestTiles=p.map(r=>r.slice());marks.push([it,best,q.hits.length]);}
  if(it%3===0&&q.hits.length){const max=Math.max(...q.hits.map(([i,j,a])=>a/weights[i][j]));
   for(const [i,j,a]of q.hits)if(a/weights[i][j]>=max*.82){weights[i][j]++;weights[j][i]++;}
  }
  if(it%25===24){p=bestTiles.map(r=>r.slice());}
 }
 return{initial,best,bestTiles,marks,calls,elapsedMs:Date.now()-start};
}
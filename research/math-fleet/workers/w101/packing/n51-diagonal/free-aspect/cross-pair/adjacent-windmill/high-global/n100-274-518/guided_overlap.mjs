/** Guided integral overlap reduction for a fixed, full raw-oblong inventory. */
function area(a,b) {
  return Math.max(0,Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]))*
    Math.max(0,Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]));
}
function score(tiles) {
  let total=0;for(let i=0;i<tiles.length;i++)for(let j=0;j<i;j++)total+=area(tiles[i],tiles[j]);
  return total;
}
function compress(tiles,width,height,side){
  return tiles.map(([k,x,y,w,h])=>[k,Math.round(x*(side-w)/(width-w)),Math.round(y*(side-h)/(height-h)),w,h]);
}
function aligned(start,span,side,others,axis,radius) {
  const max=side-span,s=start;const values=new Set([s,Math.max(0,s-radius),Math.min(max,s+radius)]);
  for(const p of others) {
    const a=p[axis],b=a+p[axis+2];
    for(const v of [a-span,a,b-span,b])if(v>=0&&v<=max&&Math.abs(v-s)<=radius)values.add(v);
  }
  return [...values].sort((a,b)=>a-b);
}
function bestPose(tiles,i,side,weights,radius,random,includeTurn) {
  const other=tiles.filter((_,j)=>j!==i),original=tiles[i],scales=weights[i].filter((_,j)=>j!==i);
  let best=Infinity,pose=null,tie=0;
  for(const w of includeTurn?[original[3],original[4]]:[original[3]]){
    const k=original[0],h=2*k+1-w,bounds=Array.isArray(side)?side:[side,side],baseX=Math.min(original[1],bounds[0]-w),baseY=Math.min(original[2],bounds[1]-h);
    const xs=aligned(baseX,w,bounds[0],other,1,radius),ys=aligned(baseY,h,bounds[1],other,2,radius);
    const scores=new Float64Array(ys.length);
    const heights=other.map(p=>ys.map(y=>Math.max(0,Math.min(y+h,p[2]+p[4])-Math.max(y,p[2]))));
    for(const x of xs){
      scores.fill(0);
      for(let j=0;j<other.length;j++){
        const p=other[j],dx=Math.min(x+w,p[1]+p[3])-Math.max(x,p[1]);
        if(dx<=0)continue;const rate=dx*scales[j],v=heights[j];
        for(let t=0;t<ys.length;t++)scores[t]+=rate*v[t];
      }
      for(let t=0;t<ys.length;t++){
        const val=scores[t];
        if(val<best){best=val;pose=[k,x,ys[t],w,h];tie=1;}
        else if(val===best&&random()<1/++tie)pose=[k,x,ys[t],w,h];
      }
    }
  }
  return pose;
}
function improve(tiles,side,seed,iterations) {
  let st=seed>>>0;function random(){st^=st<<13;st^=st>>>17;st^=st<<5;return (st>>>0)/4294967296;}
  const bounds=Array.isArray(side)?side:[side,side];
  const n=tiles.length,coords=tiles.map(t=>t.slice()),weights=Array.from({length:n},()=>Array(n).fill(1));
  let best=coords.map(t=>t.slice()),bestScore=score(coords),bestAt=0;
  if(tiles.reduce((a,[k])=>a+k*(k+1),0)>bounds[0]*bounds[1])throw Error('Tile area exceeds container');
  for(let it=1;it<=iterations&&bestScore>0;it++){
    const conflicting=[],pairs=[];let current=0;
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const a=area(coords[i],coords[j]);if(!a)continue;
      current+=a;pairs.push([i,j,a]);conflicting.push(i,j);
    }
    if(current===0){best=coords.map(t=>t.slice());bestScore=0;bestAt=it-1;break;}
    let picked=conflicting[Math.floor(random()*conflicting.length)];
    if(it%7===0)picked=Math.floor(random()*n);
    const radius=it%241===0?Math.max(...bounds):it%7===0?3:it%17===0?48:12;
    coords[picked]=bestPose(coords,picked,side,weights,radius,random,true);
    const real=score(coords);
    if(real<bestScore){best=coords.map(t=>t.slice());bestScore=real;bestAt=it;}
    // Penalize persistent collisions, including moves trapped on a flat plateau.
    if(it%13===0){
      const actual=pairs.filter(([i,j])=>area(coords[i],coords[j])>0);
      if(actual.length){
        const priorities=actual.map(([i,j])=>area(coords[i],coords[j])/weights[i][j]*(.5+random()));
        const [i,j]=actual[priorities.indexOf(Math.max(...priorities))];
        weights[i][j]++;weights[j][i]++;
      }
    }
    if(it%2500===0){
      for(let i=0;i<n;i++){coords[i]=best[i].slice();weights[i].fill(1);}
    }
  }
  for(const [k,x,y,w,h] of best)
    if(Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>bounds[0]||y+h>bounds[1])
      throw Error('Invalid in-box coordinates');
  return {tiles:best,score:bestScore,bestAt,seed,iterations};
}
export {area,score,compress,improve};

export function walkPartial(board,side,helpers,options={}){
 let rng=options.seed??1;const random=()=>((rng=(Math.imul(rng,1664525)+1013904223)>>>0)/4294967296);
 const initial={tiles:board.tiles,missing:board.missing,q:helpers.cavityQuality(side,board.tiles,board.missing)};
 let current=initial,best=initial,low=initial,attempts=0,packings=0,improvements=[],archive=[initial],saved=new Set(),final=null;
 const key=s=>s.tiles.map(t=>t.join(",")).join("/"),quality=s=>s.missing*(s.missing+1)-s.q.score;
 saved.add(key(initial));
 for(let epoch=0;epoch<(options.epochs??400);epoch++){
  if(epoch%23===22)current=archive[Math.floor(random()*archive.length)];
  const old=current.tiles,missing=current.missing,n=old.length,labels=old.map(t=>t[0]),ori=old.map(t=>t[3]-t[0]);
  const randomBias=[0.085,0.3,0,-0.03][Math.floor(random()*4)];
  const orders=helpers.alternateOrders(old,random,randomBias,random()<.5);
  const pool=[];
  for(let trial=0;trial<(options.mutations??65);trial++){
    let next=labels.slice(),newMissing=missing;
    if(trial!==0){
      const a=Math.floor(random()*n),b=Math.floor(random()*n),mode=Math.floor(random()*6);
      if(mode<2){next[a]=missing;newMissing=labels[a];}
      else if(mode<4){[next[a],next[b]]=[next[b],next[a]];}
      else if(mode===4&&a!==b){next[a]=labels[b];next[b]=missing;newMissing=labels[a];}
      else{
       const loc=Math.floor(random()*n),step=random()<.5?-1:1;
       const order=labels.map((k,i)=>[k,i]).sort((u,v)=>u[0]-v[0]),j=order[loc][1];
       const q=order[Math.min(n-1,Math.max(0,loc+step*(1+Math.floor(random()*7))))][1];
       [next[j],next[q]]=[next[q],next[j]];
      }
    }
    if(newMissing>Math.max(missing+12,low.missing+18))continue;
    attempts++;if(Math.max(...helpers.minExtents(next,orders))>side)continue;
    const fit=helpers.fitPartialOrders(side,next,orders,ori,{nodes:options.orientationNodes??100});
    if(!fit.tiles)continue;packings++;
    const tiles=helpers.randomLegalCoordinates(fit.tiles,orders,side,random),q=helpers.cavityQuality(side,tiles,newMissing);
    const cand={tiles,missing:newMissing,q},finger=key(cand);
    if(saved.has(finger))continue; saved.add(finger);
    if(newMissing<low.missing){low=cand;improvements.push({epoch,criterion:"missing",missing:newMissing,score:q.score});}
    if(quality(cand)<quality(best)){best=cand;improvements.push({epoch,criterion:"cavity",missing:newMissing,score:q.score});}
    if(q.score===q.uncovered){final=cand;break;}
    pool.push(cand);
  }
  if(final)break;
  if(!pool.length)continue;
  pool.sort((a,b)=>quality(a)-quality(b));const s=random();
  current=s<.6?pool[0]:s<.76?pool[Math.min(pool.length-1,1)]:pool[Math.floor(random()*pool.length)];
  if(epoch%3===0){archive.push(current);archive.sort((a,b)=>quality(a)-quality(b));if(archive.length>25)archive.splice(random()<.5?archive.length-1:6+Math.floor(random()*(archive.length-6)),1);}
 }
 return {owner:board.owner,source:board.index,attempts,packings,best,low,improvements,final};
}
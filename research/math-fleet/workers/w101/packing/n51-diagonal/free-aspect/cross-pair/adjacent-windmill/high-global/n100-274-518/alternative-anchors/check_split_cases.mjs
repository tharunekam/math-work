/** Test every geometrically admissible area split in each selected frame.
 * A shape key is shared across frames and can be reloaded from the original
 * packet before continuing an interrupted run.
 */
export function checkSplitCases(cases,computeSplits,eventBox,memo,cap=6000) {
  const rows=[],shapes=[];
  function count(word){let n=0;for(let m=BigInt('0x'+word);m;m&=m-1n)n++;return n;}
  for(const c of cases){
    const split=computeSplits(c.sizes,c.mask,22);
    if(!split.complete)throw Error('case outside the 22-flexible-label scope');
    let excluded=0,open=0,positive=null;const routes=[];
    for(const masks of split.assignments){
      const order=[0,1].sort((a,b)=>count(masks[a])-count(masks[b])||c.sizes[a][0]-c.sizes[b][0]);
      const keys=[],results=[];let closed=false;
      for(const hole of order){
        if(count(masks[hole])>26)continue;
        const [w,h]=c.sizes[hole],key=w+'x'+h+'/'+masks[hole];
        if(!memo.has(key)){const r=eventBox(w,h,masks[hole],cap);memo.set(key,r);shapes.push([key,r]);}
        const v=memo.get(key);keys.push(key);results[hole]=v;
        if(v.status==='excluded'){closed=true;break;}
      }
      if(closed)excluded++;
      else if(results[0]?.solution&&results[1]?.solution)positive={masks,solutions:results.map(v=>v.solution)};
      else open++;
      routes.push([masks,keys,closed?'excluded':positive?'witness':'open']);if(positive)break;
    }
    rows.push({...c,assignments:split.assignments.length,excluded,open,positive,routes});if(positive)break;
  }
  return {rows,shapes};
}

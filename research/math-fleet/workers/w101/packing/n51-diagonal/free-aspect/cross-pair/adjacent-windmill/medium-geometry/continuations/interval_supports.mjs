/** Test continuous support for each future rectangle, using the widths left by the
 * already-started rectangles. A tile can occupy a row only if all other future
 * tiles can supply the rest of its width. It must occupy every row whose width
 * the other labels cannot supply at all. Both orientations are tested. */
export function intervalSupports(ks,{minimum=0,directions=null}={}) {
  const orientation=directions??ks.map(k=>[[k,k+1],[k+1,k]]);
  const stats={calls:0,labels:0,impossible:0,orientations:0};
  function apply(first,rem,end,can) {
    if(ks.length<minimum)return true;
    const H=end.length-1,levels=[],widths=[];let width=0;
    for(let y=first;y<H;y++){
      if(y!==first&&!end[y])continue;
      width+=end[y];levels.push(y);widths.push(width);
    }
    levels.push(H);stats.calls++;
    for(let m=rem;m;m&=m-1) {
      const bit=m&-m,other=rem^bit;stats.labels++;
      let firstMust=H,lastMust=first;
      for(let j=0;j<widths.length;j++)if(!can(other,widths[j])){
        firstMust=Math.min(firstMust,levels[j]);lastMust=levels[j+1];
      }
      let fits=false;
      for(const [w,h] of orientation[31-Math.clz32(bit)]) {
        if(lastMust-firstMust>h)continue;
        let start=first;stats.orientations++;
        for(let j=0;j<=widths.length;j++){
          if(j<widths.length&&widths[j]>=w&&can(other,widths[j]-w))continue;
          const stop=levels[j];
          if(Math.max(start,lastMust-h)<=Math.min(stop-h,firstMust)){fits=true;break;}
          start=levels[j+1];
        }
        if(fits)break;
      }
      if(!fits){stats.impossible++;return false;}
    }
    return true;
  }
  return {apply,stats};
}

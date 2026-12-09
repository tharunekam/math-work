'use strict';
function audit(maximumRadius=80) {
  let thresholds=0, occupiedCaps=0, capPoints=0, orderedPairs=0, distinctPairs=0;
  for(let D=2;D<=maximumRadius;D++){
    for(let L=1;L<D;L++){
      const gap=D-L;
      for(let t=gap;3*t*t<4*gap*gap;t++){
        const threshold=D*D+t*t-L*L;
        if(!(threshold>0 && 3*D*D*t*t<threshold*threshold))throw Error('projection threshold');
        thresholds++;
        const points=[];
        for(let x=-t;x<=t;x++)for(let y=-t;y<=t;y++){
          if(x*x+y*y===t*t && (x-D)*(x-D)+y*y<=L*L)points.push([x,y]);
        }
        if(points.length)occupiedCaps++;
        capPoints+=points.length;
        for(const [x,y] of points)for(const [u,v] of points){
          orderedPairs++;
          if(x!==u || y!==v)distinctPairs++;
          if((x-u)*(x-u)+(y-v)*(y-v)>=t*t)throw Error('short cap chord');
        }
      }
    }
  }
  return {maximumRadius,thresholds,occupiedCaps,capPoints,orderedPairs,distinctPairs,violations:0,
    arithmetic:'exact integer operations below 2^53',nativeLean:'pending'};
}
module.exports={audit};
if(require.main===module)process.stdout.write(JSON.stringify(audit(),null,2)+'\n');

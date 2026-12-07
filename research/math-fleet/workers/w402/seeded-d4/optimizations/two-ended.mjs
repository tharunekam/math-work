export function twoSidedReader(raw,config){
const before=raw.indexOf('    for (const depth of [3, 7, 15])',raw.indexOf('  function prune('));const stop=raw.indexOf('    return targets;',before);
const fn=`    function singles(distance) {
      let pending=targets;while(pending){
        const t=31-Math.clz32(pending);pending^=1<<t;
        function path(a,b,used,left){
          bothCalls++;pruningCalls++;
          let outward=graph[a];if(a===start&&allowedStart!==null)outward&=allowedStart;
          if(left===1)return !!(outward&(1<<b));
          const fromA=outward&~used,fromB=graph[b]&~used;
          if(!fromA||!fromB)return false;
          if(left===2){twoClosures++;return !!(fromA&fromB);}
          const backwards=${config.mode==='size'?'popcount(fromB)<popcount(fromA)':config.mode==='single'?'(fromB&(fromB-1))===0&&(fromA&(fromA-1))!==0':config.mode==='static'?'popcount(graph[b])<popcount(graph[a])':'false'};
          if(backwards)opposite++; let choices=backwards?fromB:fromA;
          while(choices){const next=31-Math.clz32(choices),bit=1<<next;choices^=bit;
            if(backwards?path(a,next,used|bit,left-1):path(next,b,used|bit,left-1))return true;
          }return false;
        }
        if(path(start,t,(1<<start)|(1<<t),distance))targets^=1<<t;
      }
    }
    for(const depth of [3,7,15]){
      if(!targets)break;
      if(depth===15&&!(byteHints[Math.floor(currentNode/8)]&(1<<(currentNode%8))))continue;
      if(depth>=${config.minDepth}&&popcount(targets)<=${config.maxTargets})singles(depth);else walk(start,1<<start,depth);
    }\n`;
return (raw.slice(0,before)+fn+raw.slice(stop)).replace('let directRows=0;','let bothCalls=0,opposite=0,twoClosures=0;let directRows=0;').replace('return {directRows,firstGuardSkips','return {bothCalls,opposite,twoClosures,directRows,firstGuardSkips');
}

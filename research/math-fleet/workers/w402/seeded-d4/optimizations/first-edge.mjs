export function rootSubsetReader(raw){
  const a=raw.indexOf('    function walk(vertex,used,remaining)'),b=raw.indexOf('  function groupRows',a);
  const sc=`    function calculate(depth, allowed, initial, lowFirst) {
      let pending=initial,calls=0;
      function walk(v,used,left){
        calls++;
        let choices=graph[v]&~used;
        if(v===start)choices&=allowed;
        if(left===1){pending&=~choices;return;}
        while(choices&&pending){let bit; if(lowFirst)bit=choices&-choices;else bit=1<<(31-Math.clz32(choices));
          choices^=bit;walk(31-Math.clz32(bit),used|bit,left-1);}
      }
      walk(start,1<<start,depth);return {pending,calls};
    }
    for(const [phase,depth] of [3,7,15].entries()){
      if(!targets)break;
      if(depth===15&&!(byteHints[Math.floor(currentNode/8)]&(1<<(currentNode%8))))continue;
      const allowed=allowedStart===null?graph[start]:allowedStart, full=calculate(depth,allowed,targets,false);pruningCalls+=full.calls;
      let best={...full,choice:3};
      if(allowedStart===null){
        const lo=allowed&-allowed,hi=allowed?1<<(31-Math.clz32(allowed)):0;
        if((lo|hi)!==allowed)throw Error('deficient pivot exceeds two old neighbors');
        for(const [choice,edge] of [[0,0],[1,lo],[2,hi]]){
          const r=choice?calculate(depth,edge,targets,false):{calls:0,pending:targets};
          if(r.pending===full.pending&&r.calls<best.calls)best={...r,choice};
        }
        if(!advice[currentNode])advice[currentNode]=[];
        advice[currentNode][phase]=best.choice;
      }
      const row=byPhase[phase][Number(allowedStart!==null)];
      row.base+=full.calls;row.restricted+=best.calls;row.events++;
      row.hist[best.choice]++;targets=best.pending;
    }
    return targets;
  }\n`;
return (raw.slice(0,a)+sc+raw.slice(b)).replace('let directRows=0;', 'const advice=[],byPhase=Array.from({length:3},()=>Array.from({length:2},()=>({base:0,restricted:0,events:0,hist:[0,0,0,0]})));let directRows=0;').replace('return {directRows,firstGuardSkips','return {advice,byPhase,directRows,firstGuardSkips');
}

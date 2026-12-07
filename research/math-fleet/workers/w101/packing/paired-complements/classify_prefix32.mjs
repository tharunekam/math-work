import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {eventsFrom} from "../n51-diagonal/rectangle_interval_squares.mjs";

export const eligiblePrefixes=[19,20,23,27,28,31,32];

// A first square with minimum tile count in a tiling by at least three
// squares uses at most floor(m/3) scales. All output masks use label k at bit k-1.
export function smallPairedSquareCandidates(prefixes=eligiblePrefixes) {
  if(!prefixes.length||prefixes.some(m=>!Number.isInteger(m)||m<1||m>32))throw Error("prefix bound 32");
  const hi=Math.max(...prefixes),half=Math.floor(hi/2),maxCount=Math.floor(hi/3);
  const oddBits=0x55555555,parityCache=new Map([[0,true]]);
  function stripe(mask) {
    const odd=(mask&oddBits)>>>0;
    if(parityCache.has(odd))return parityCache.get(odd);
    let reachable=1n,total=0;
    for(let k=1;k<=hi;k+=2)if((odd >>> (k-1))&1){
      total+=k; reachable|=reachable<<BigInt(k);
    }
    const ok=total%2===0 && Boolean(reachable & (1n<<BigInt(total/2)));
    parityCache.set(odd,ok);
    return ok;
  }
  function halves(start,count) {
    const result=[{area:0,count:0,mask:0,max:0}];
    for(let k=start;k<start+count;k++){
      const old=result.length;
      for(let j=0;j<old;j++){
        const prev=result[j];
        if(prev.count<maxCount)result.push({area:prev.area+k*k,count:prev.count+1,
          mask:prev.mask+2**(k-1),max:k});
      }
    }
    return result;
  }
  const left=halves(1,half),right=halves(half+1,hi-half),byArea=new Map();
  for(const r of right){
    const group=byArea.get(r.area)??[];group.push(r);byArea.set(r.area,group);
  }
  const candidates=[],tally={size_and_square:0,dimensions:0,own_stripes:0,both_stripes:0};
  let maxArea=0;
  for(let k=hi-maxCount+1;k<=hi;k++)maxArea+=2*k*k;
  for(let side=2;side*side<=maxArea;side+=2){
    const target=side*side/2;
    for(const a of left){
      if(a.area>target||a.count>maxCount)continue;
      const matches=byArea.get(target-a.area);
      if(!matches)continue;
      for(const b of matches){
        const count=a.count+b.count;if(!count||count>maxCount)continue;
        tally.size_and_square++;
        const largest=Math.max(a.max,b.max);if(2*largest>side)continue;
        tally.dimensions++;
        const mask=a.mask+b.mask;if(!stripe(mask))continue;
        tally.own_stripes++;
        const good=prefixes.reduce((bits,m,i)=>largest<=m&&3*count<=m&&
          stripe(((2**m-1)^mask)>>>0)?bits+2**i:bits,0);
        if(!good)continue;
        tally.both_stripes++;
        candidates.push([mask,side,count,good]);
      }
    }
  }
  return {prefixes,maxCount,tally,candidates};
}

export function runSmallBoardRange(input,start,end,cap=100000) {
  if(!Number.isInteger(start)||start<0||!Number.isInteger(end)||end<start||
    end>input.candidates.length)throw Error("invalid range");
  const result={start,end,cap,checked:0,excluded:0,nodes:0,projection_count:0,
    coordinate_nodes:0,positives:[],partials:[]};
  for(let i=start;i<end;i++){
    const [mask,side,count,flags]=input.candidates[i];
    const v=eventsFrom(side,side,mask.toString(16),cap,true,"domino");
    result.checked++;result.nodes+=v.visits;result.projection_count+=v.complete;
    result.coordinate_nodes+=v.geoNodes;
    if(v.status==="excluded"){result.excluded++;continue;}
    const row={index:i,mask:mask.toString(16),side,count,prefixes:input.prefixes.filter((_,j)=>flags&(2**j)),
      status:v.status,visits:v.visits,roots:v.roots,solution:v.solution,partialFirstRow:v.partialFirstRow};
    if(v.status==="witness")result.positives.push(row);
    else if(v.status==="partial")result.partials.push(row);
    else throw Error("unexpected incomplete exclusion in full-board search");
  }
  return result;
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [startText,endText,out,capText]=process.argv.slice(2);
  const input=smallPairedSquareCandidates(),start=Number(startText),end=Number(endText);
  const row=runSmallBoardRange(input,start,end,Number(capText??100000));
  fs.writeFileSync(out,JSON.stringify({input:input.tally,result:row},null,2)+"\n");
}

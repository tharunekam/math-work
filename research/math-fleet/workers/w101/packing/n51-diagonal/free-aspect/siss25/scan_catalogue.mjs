import {readFileSync,writeFileSync,readdirSync} from "node:fs";
import {allLifts} from "../../signed_squared_square_lifts.mjs";
import {unpackBouwkamp} from "../siss/unpack_bouwkamp.mjs";
import {crossingChoices} from "../squared_crossing_choices.mjs";
export function scanBouwkampLine(code,originalLine,limit,seen) {
  const [side,tiles]=unpackBouwkamp(code);
  const unjoined=allLifts(side,tiles,limit),crossings=crossingChoices(tiles);
  const tests=unjoined.status==="rigid modulo scale"||crossings.length===1
    ? [[null,unjoined]] : crossings.map(c=>[Array.from(c),allLifts(side,tiles,limit,0,c)]);
  const summaries=[],boards=[];
  for(const [cross,r] of tests){
    summaries.push([cross,r.status,r.signed??0,r.checked??0,r.valid??0,r.out?.size??0]);
    for(const [mask,[s,geometry,certificate]] of (r.out??[])){
      if(seen.has(mask))continue;seen.add(mask);
      boards.push({originalLine,crossings:cross,side:s,tiles:geometry,certificate,mask});
    }
  }
  return {summary:[originalLine,summaries],boards};
}
if(process.argv[1] && import.meta.url.endsWith("/"+process.argv[1].split("/").at(-1))){
  const [source,first,last,out]=process.argv.slice(2),lines=readFileSync(source,"utf8").trim().split(/\r?\n/);
  const seen=new Set;
  for(const name of readdirSync(out).filter(n=>n.startsWith("through52-coordinates-"))){
    for(const b of JSON.parse(readFileSync(out+"/"+name,"utf8")))seen.add(b.mask);
  }
  for(let start=Number(first);start<=Number(last);start+=280){
    const rows=[],found=[];
    for(let i=start;i<=Math.min(Number(last),start+279);i++){
      const q=scanBouwkampLine(lines[i],i,52,seen);
      rows.push(q.summary);found.push(...q.boards);
    }
    if(found.length)writeFileSync(out+"/through52-coordinates-"+start+"-0.json",JSON.stringify(found)+"\n");
    writeFileSync(out+"/through52-source-"+start+".json",JSON.stringify({order:25,
      source:"https://www.squaring.net/sq/ss/siss/o25/o25siss.bkp",attribution:"Stuart Anderson, Squaring the Square",
      maximumRawLabel:52,rows})+"\n");
    console.log(JSON.stringify({start,rows:rows.length,found:found.length,totalBoards:seen.size}));
  }
}

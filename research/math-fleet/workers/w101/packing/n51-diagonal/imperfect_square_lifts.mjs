import {readFile} from "node:fs/promises";
import {allLifts} from "./signed_squared_square_lifts.mjs";

export function squaredSeed(bouwkamp, order) {
  const nums = bouwkamp.split("*")[0].match(/\d+/g).map(Number);
  const [count,side,height,...sizes] = nums;
  if (count!==order || height!==side || sizes.length!==order || side<1)
    throw Error("Malformed Bouwkamp record");
  const skyline=Array(side).fill(0),tiles=[];
  for (const k of sizes) {
    const y=Math.min(...skyline), x=skyline.indexOf(y);
    if (k<1 || x+k>side || y+k>side || skyline.slice(x,x+k).some(z=>z!==y))
      throw Error("Source square does not fit");
    for (let j=x;j<x+k;j++) skyline[j]+=k;
    tiles.push([k,x,y,k,k]);
  }
  if (skyline.some(y=>y!==side)) throw Error("Incomplete source square");
  return {side,tiles};
}

const [orderText,maxText,file] = process.argv.slice(2);
const order=Number(orderText), max=Number(maxText);
if (!Number.isSafeInteger(order)||order<1||!Number.isSafeInteger(max)||max<1)
  throw Error("Usage: node imperfect_square_lifts.mjs ORDER MAX_RAW_LABEL [BKP_FILE]");
const url=`https://www.squaring.net/sq/ss/siss/o${order}/o${order}siss.bkp`;
const source=file ? await readFile(file,"utf8") : await (async()=>{
  const r=await fetch(url);
  if(!r.ok)throw Error("Bouwkamp table unavailable: "+r.status);
  return r.text();
})();
const masks=new Set();
for (const [line,input] of source.trim().split(/\r?\n/).entries()) {
  const seed=squaredSeed(input,order);
  const answer=allLifts(seed.side,seed.tiles,max);
  if(answer.status!=="rigid modulo scale"){
    console.error(JSON.stringify({line,status:answer.status}));
    continue;
  }
  for(const [mask,[side,tiles,certificate]] of answer.out) {
    if(masks.has(mask))continue;
    masks.add(mask);
    console.log(JSON.stringify({mask,side,tiles,originalLine:line,certificate}));
  }
}

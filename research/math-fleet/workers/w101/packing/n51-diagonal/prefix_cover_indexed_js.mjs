import fs from "node:fs";
import {fileURLToPath} from "node:url";

/** Search arbitrary numbers of boards in one fixed prefix. Preindex each
 * label in masks that already fit the prefix; row identifiers remain local.
 */
export function prefixCover(raw,prefix) {
  const all=(1n<<BigInt(prefix))-1n;
  const masks=[...new Set(raw)].filter(m=>m>0n&&m<=all);
  const known=new Set(masks),col=Array.from({length:prefix},()=>[]);
  const bits=Array.from({length:prefix},(_,j)=>1n<<BigInt(j));
  for(const m of masks)for(let j=0;j<prefix;j++)if(m&bits[j])col[j].push(m);
  const rank=Array.from({length:prefix},(_,j)=>j).sort((a,b)=>col[a].length-col[b].length);
  const memo=new Set();let nodes=0,checks=0;const trail=[];
  function solve(need,root){
    nodes++;
    if(!need)return true;
    if(!root&&known.has(need)){trail.push(need);return true;}
    if(memo.has(need))return false;
    let best=null,examined=0;
    const blocked=all^need;
    for(const j of rank)if(bits[j]&need){
      const opts=[];
      for(const candidate of col[j]){
        checks++;
        if(!(candidate&blocked)&&(!root||candidate!==all)){
          opts.push(candidate);if(best&&opts.length>=best.length)break;
        }
      }
      if(!opts.length){memo.add(need);return false;}
      if(!best||opts.length<best.length)best=opts;
      if(best.length===1||++examined===4)break;
    }
    for(const first of best){trail.push(first);if(solve(need^first,false))return true;trail.pop();}
    memo.add(need);return false;
  }
  const status=solve(all,true);
  if(status&&(trail.length<2||trail.reduce((m,row)=>{if(m&row)throw Error("Overlap");return m|row;},0n)!==all))throw Error("Not a complete prefix partition");
  return {prefix,catalogued:masks.length,nodes,checks,memo:memo.size,
    status:status?"WITNESS":"EXHAUSTED",witness:trail.map(x=>x.toString(16))};
}

export function readDelta(bytes,limit) {
  const full=(1n<<BigInt(limit))-1n, masks=[];let current=0n,delta=0n,shift=0n;
  for(const c of bytes){
    delta|=BigInt(c&127)<<shift;
    if(c&128){shift+=7n;continue;}
    if(delta===0n)throw Error("Invalid zero delta");
    current+=delta;delta=shift=0n;
    if(current>full)break;
    masks.push(current);
  }
  if(shift)throw Error("Incomplete delta");
  return masks;
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [delta,extra,low,high]=process.argv.slice(2);
  const pool=readDelta(fs.readFileSync(delta),Number(high)).concat(
    JSON.parse(fs.readFileSync(extra,"utf8")).map(m=>BigInt("0x"+m)));
  for(let n=Number(low);n<=Number(high);n++){
    if(n*(n+1)*(n+2)/3%4===0)console.log(JSON.stringify(prefixCover(pool,n)));
  }
}

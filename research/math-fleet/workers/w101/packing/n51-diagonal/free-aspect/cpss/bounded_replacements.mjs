import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {fileURLToPath,pathToFileURL} from "node:url";
import path from "node:path";
import {decode,fourCorners,parityCircuit} from "./scan_isomers.mjs";
import {incompatibleEqualSpans} from "./small_quilts.mjs";
import {edgeSystem,allLifts} from "../../signed_squared_square_lifts.mjs";

function scanHigher(row, parentLimit, labelLimit) {
  const {side,tiles}=decode(row),points=fourCorners(tiles), results=[];
  for(let index=0;index<2**points.length;index++) {
    const joins=new Map(points.map((p,j)=>[p,(index>>j)&1])),edges=edgeSystem(side,tiles,joins);
    const impossible=incompatibleEqualSpans(tiles,edges.ids);
    if(impossible){results.push({index,impossible});continue;}
    const parity=parityCircuit(tiles,edges,1);
    if(parity){results.push({index,parity});continue;}
    const a=allLifts(side,tiles,labelLimit,1,joins,parentLimit);
    results.push({index,status:a.status,signed:a.signed||0,checked:a.checked||0,placements:a.valid||0,boards:a.out||new Map()});
  }
  return results;
}
function validate(width, mask, rects) {
  let seen=0n,total=0;
  for(const [i,[k,x,y,w,h]] of rects.entries()) {
    if(Math.min(w,h)!==k || Math.abs(w-h)!==1 || k<1 || x<0 || y<0 ||
       x+w>width || y+h>width+1 || (seen & (1n<<BigInt(k-1)))) throw Error("bad rectangle");
    if(rects.slice(0,i).some(([,a,b,c,d])=>x<a+c && a<x+w && y<b+d && b<y+h))
      throw Error("positive-area overlap");
    seen |= 1n<<BigInt(k-1); total += w*h;
  }
  if(seen.toString(16)!==mask || total!==width*(width+1)) throw Error("bad certificate");
}
function scanRange(order, records, low, high, parentLimit, labelLimit, old) {
  const found=new Map(), checks=[], samples=[];
  for(let i=low;i<Math.min(high,records.length);i++) {
    const row=records[i],cases=scanHigher(row,parentLimit,labelLimit),tally={source_row:i,systems:cases.length,signed:0,checked:0,placements:0,retained:0};
    for(const c of cases) {
      tally.signed+=c.signed||0;tally.checked+=c.checked||0;tally.placements+=c.placements||0;
      for(const [mask,[width,rects,certificate]] of c.boards||[]) {
        const key=width+":"+mask;
        if(found.has(key)||old.has(key))continue;
        validate(width,mask,rects);
        found.set(key,[width,mask,i,c.index,...certificate]);tally.retained++;
        if(samples.length<3)samples.push({width,mask,rects,row:i,choice:c.index,certificate});
      }
    }
    checks.push(tally);
  }
  return {order,first_record:low,last_record_exclusive:Math.min(high,records.length),parent_limit:parentLimit,
    child_label_limit:labelLimit,columns:["parent","children_hex_k_minus_one","source_row","four_way_contact_choice","low_gray","high_gray","scale"],
    checks,rows:[...found.values()].sort((a,b)=>a[0]-b[0]||a[1].localeCompare(b[1])),samples};
}

export {scanRange};

if(process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [order,low,high]=process.argv.slice(2,5).map(Number), out=process.argv[5];
  const read = u=>JSON.parse(readFileSync(new URL(u,import.meta.url),"utf8"));
  const original=read("../physical-macros/verified-archive-recipes.json").rules;
  const c24=read("./replacement-certificates-order-24.json").rows;
  const c25=read("./replacement-certificates-order-25.json").rows;
  const old=new Set([...original,...c24,...c25].map(([p,m])=>p+":"+m));
  const table=read("./published-isomers-24-27.json").orders[order];
  if(!out || !table || ![low,high].every(Number.isSafeInteger) || low<0 ||
     high>table.records.length || high<=low || old.size!==5146) throw Error("Invalid range or rule archive");
  const result=scanRange(order,table.records,low,high,280,130,old);
  mkdirSync(out,{recursive:true});
  // Partition by row count as well as source range so each artifact remains readable.
  const {rows,...summary}=result;
  const group=order+"-"+low+"-"+high;
  for(let i=0;i<rows.length;i+=3000) {
    const name=group+"-part-"+Math.floor(i/3000)+".json";
    writeFileSync(path.join(out,name),JSON.stringify({order,low,high,columns:summary.columns,rows:rows.slice(i,i+3000)})+"\n");
  }
  writeFileSync(path.join(out,group+"-summary.json"),JSON.stringify({...summary,recipe_count:rows.length})+"\n");
  console.log(JSON.stringify({order,low,high,distinct_replacements:rows.length}));
}

import {readFileSync,readdirSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {loadRecipes,replayRectangle,validateRectangle} from "../../../raw_rectangle_recipes.mjs";
import {decode,fourCorners} from "../../cpss/scan_isomers.mjs";

export function coordinateRules(original,rawSources,compoundSources,templates,expected) {
  const rules=new Map();
  function add(k,hex,tiles,origin) {
    validateRectangle(k,k+1,BigInt("0x"+hex),tiles);
    const key=k+":"+hex;
    if(!rules.has(key))rules.set(key,[k,hex,tiles,origin]);
  }
  for(const [k,choices] of original.byParent)for(const [h,donor] of choices)
    add(k,h,donor.tiles,["legacy",donor.source]);
  for(const [name,data] of rawSources)for(const [k,h,tiles] of data.placements??data)
    add(k,h,tiles,["raw",name]);
  const modelCache=new Map();
  for(const [order,rows] of compoundSources)for(const [k,h,i,choice,left,right,scale] of rows) {
    if(rules.has(k+":"+h))continue;
    const key=order+"/"+i+"/"+choice;
    if(!modelCache.has(key)) {
      const {side,tiles}=decode(templates.orders[order].records[i]);
      const joins=new Map(fourCorners(tiles).map((v,j)=>[v,(choice>>j)&1]));
      modelCache.set(key,[[side,tiles],joins]);
    }
    const [source,joins]=modelCache.get(key);
    const tiles=replayRectangle(k,source,left,right,joins);
    add(k,h,tiles,["compound",order,i,choice,left,right,scale]);
  }
  if(rules.size!==expected.length)throw Error("Different rule counts");
  return expected.map(([k,h])=>{
    const row=rules.get(k+":"+h);
    if(!row)throw Error("Missing certified replacement "+k+":"+h);
    return row;
  });
}

if(process.argv[1]===fileURLToPath(import.meta.url)) {
  const root=new URL("../../../",import.meta.url);
  const get=p=>JSON.parse(readFileSync(new URL(p,root),"utf8"));
  const shardNames=readdirSync(root).filter(s=>/^raw-rectangular-donors-order(?:[2-9]|10-\d+)\.json$/.test(s)).sort();
  const compound=[24,25].map(k=>[k,get("free-aspect/cpss/replacement-certificates-order-"+k+".json").rows]);
  for(const path of get("free-aspect/cpss/order26-bounded-index.json").source_files)
    compound.push([26,get(path.split("/n51-diagonal/")[1]).rows]);
  const rows=coordinateRules(loadRecipes(),shardNames.map(n=>[n,get(n)]),compound,
    get("free-aspect/cpss/published-isomers-24-27.json"),get("free-aspect/siss22-high/pinned-catalog-62136/rules-8553.json"));
  for(const row of rows)process.stdout.write(JSON.stringify(row)+"\n");
}

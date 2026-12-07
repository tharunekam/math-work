import {readFileSync, writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {refineSquares} from "./refine_square_inventories.mjs";

/** Proper oblong dissections strictly decrease the short side of each child.
 * Processing parent sizes in order thus exhausts all finite substitution depths. */
export function closeOblongs(rules,n) {
  const domains=[], recipes=new Map(), perSize=[];
  for(const [k,roots] of [...rules].sort((a,b)=>a[0]-b[0])) {
    const singleton=1n<<BigInt(k-1);
    const proper=roots.filter(h=>BigInt("0x"+h)!==singleton);
    if(proper.some(h=>BigInt("0x"+h)>=singleton)) throw Error("non-decreasing proper dissection at "+k);
    const expanded=refineSquares(proper,n,domains);
    if(!expanded.stats.finished) throw Error("unfinished oblong size "+k);
    if(k<=n) expanded.outputs.set(singleton,null);
    domains.push([k,[...expanded.outputs.keys()].map(m=>m.toString(16))]);
    recipes.set(k,expanded.outputs);
    perSize.push({k,physical:expanded.outputs.size,search:expanded.stats});
  }
  return {domains,recipes,perSize};
}

function expandRecipe(recipe,recipes) {
  if(!recipe) return null;
  const [raw,changes]=recipe;
  return {raw,substitutions:changes.map(([parent,mask])=>({
    parent,mask,proof:expandRecipe(recipes.get(parent).get(BigInt("0x"+mask)),recipes)
  }))};
}

export function checkPrefix(input,n) {
  const {domains,recipes,perSize}=closeOblongs(input.rules,n);
  const bySide=new Map(),cases=[],full=(1n<<BigInt(n))-1n;
  for(const [prefix,left,right] of input.cases) {
    if(prefix!==n) continue;
    for(const side of [right,left]) {
      if(n>52 && side===left && !bySide.get(right).outputs.size) break;
      if(bySide.has(side)) continue;
      const result=refineSquares(input.roots[side],n,domains);
      if(!result.stats.finished) throw Error("unfinished square side "+side);
      bySide.set(side,result);
    }
    const a=bySide.get(left),b=bySide.get(right),witnesses=[];
    for(const [mask,recipe] of (a?.outputs??[])) {
      const rest=full^mask;
      if(b.outputs.has(rest)) witnesses.push({leftMask:mask.toString(16),rightMask:rest.toString(16),
        left:expandRecipe(recipe,recipes),right:expandRecipe(b.outputs.get(rest),recipes)});
    }
    cases.push({left,right,leftSearch:a?.stats??null,rightSearch:b.stats,witnesses});
  }
  return {n,catalogue:input.catalogue,rawOblongs:input.raw_oblongs,perSize,cases};
}

if(process.argv[1] && pathToFileURL(resolve(process.argv[1])).href===import.meta.url) {
  const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
  for(const n of [...new Set(input.cases.map(c=>c[0]))]) {
    const result=checkPrefix(input,n);
    writeFileSync(resolve(process.argv[3],"prefix-"+n+".json"),JSON.stringify(result));
    console.log(JSON.stringify({n,physicalOblongs:result.perSize.reduce((s,r)=>s+r.physical,0),
      cases:result.cases.map(c=>[c.left,c.right,c.leftSearch?.unique??null,c.rightSearch.unique,c.witnesses.length])}));
  }
}

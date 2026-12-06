import {readFileSync,writeFileSync} from "node:fs";
import {resolve} from "node:path";
import {pathToFileURL} from "node:url";
import {closeOblongs} from "./nested_square_complements.mjs";
import {refineSquares} from "./refine_square_inventories.mjs";

export function arithmeticTriples(n) {
  const area=n*(n+1)*(n+2)/3, triples=[];
  for(let a=2;3*a*a<=area;a+=2) for(let b=a;a*a+2*b*b<=area;b+=2) {
    const c=Math.sqrt(area-a*a-b*b);
    if(Number.isInteger(c) && c>=b && c%2===0) triples.push([a,b,c]);
  }
  return triples;
}

/** Enumerate two disjoint inventories; the third one is determined uniquely.
 * The low-label buckets only remove pairs with a proven shared raw label. */
export function joinThree(full,boards) {
  const [a,b,c]=[...boards].sort((x,y)=>x.outputs.size-y.outputs.size);
  const groups=new Map();
  for(const mask of b.outputs.keys()){
    const low=Number(mask&4095n);
    if(!groups.has(low)) groups.set(low,[]);
    groups.get(low).push(mask);
  }
  let compared=0,disjoint=0;
  for(const left of a.outputs.keys()){
    const low=Number(left&4095n);
    for(const [key,items] of groups){
      if(key&low) continue;
      for(const middle of items) {
        compared++;
        if(left&middle) continue;
        disjoint++;
        const remaining=full^(left|middle);
        if(c.outputs.has(remaining)) return {compared,disjoint,witnesses:[
          [a.side,left.toString(16),a.outputs.get(left)],
          [b.side,middle.toString(16),b.outputs.get(middle)],
          [c.side,remaining.toString(16),c.outputs.get(remaining)]
        ]};
      }
    }
  }
  return {compared,disjoint,witnesses:null};
}

export function runTriplePrefix(n, roots, tripleCases, rules, existingDomains) {
 const full=(1n<<BigInt(n))-1n, domains=existingDomains??closeOblongs(rules,n).domains, maps=new Map(),rows=[];
 const geometry=(s)=>{
    if(!maps.has(s)){
      const result=refineSquares(roots(s),n,domains);
      if(!result.stats.finished)throw Error("incomplete side "+s);
      maps.set(s,{side:s,outputs:result.outputs,stats:result.stats});
    }
    return maps.get(s);
 };
 for(const sides of tripleCases){
   const boards=[];
   for(const side of [...sides].reverse()){
      const b=geometry(side);boards.push(b);
      if(!b.outputs.size)break;
   }
   let result={compared:0,disjoint:0,witnesses:null};
   if(boards.length===3 && boards.every(v=>v.outputs.size))result=joinThree(full,boards);
   rows.push({sides,examined:boards.map(b=>[b.side,b.outputs.size]),...result});
   if(result.witnesses)break;
 }
 return {n,rows,side_searches:[...maps].map(([side,b])=>[side,b.stats])};
}

if(process.argv[1] && pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
  const input=JSON.parse(readFileSync(process.argv[2],"utf8"));
  for(const [key,arithmetic] of Object.entries(input.triples)){
    const n=Number(key), viable=arithmetic.filter(t=>t.every(s=>input.roots[s].length));
    const result=runTriplePrefix(n,s=>input.roots[s],viable,input.rules);
    result.arithmetic=arithmetic.length;
    result.absentRootShapes=arithmetic.length-viable.length;
    writeFileSync(resolve(process.argv[3],"three-prefix-"+n+".json"),JSON.stringify(result));
    if(result.rows.some(r=>r.witnesses))break;
  }
}

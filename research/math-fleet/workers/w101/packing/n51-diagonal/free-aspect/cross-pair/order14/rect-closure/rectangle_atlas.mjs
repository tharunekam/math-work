// Run with Node from any directory. The input files are immutable worker datasets.
// Recipe indices describe spatial diagrams whose tiles can be transposed into each box.
import {readFileSync,readdirSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {geometricDescendantBounds} from "../../../siss22-high/geometric_descendant_bounds.mjs";
import {expandRectangles} from "./expand_rectangles.mjs";
function read(name){return JSON.parse(readFileSync(new URL(name,import.meta.url),"utf8"));}
function names(where,pattern){return readdirSync(new URL(where,import.meta.url)).filter(s=>pattern.test(s)).sort();}
const low=(1n<<52n)-1n;
export function rawRectangles() {
 const index=new Map;
 function add(row,origin){const [u,v,h,...data]=row,k=[u,v,h].join(",");if(!index.has(k))index.set(k,[u,v,h,origin,...data]);}
 for(const [pat,origin] of [[/^historic-\d+\.json$/,1],[/^spsr-.*\.json$/,0]])
  for(const filename of names("../baseline/",pat))for(const row of read("../baseline/"+filename))add(row,origin);
 for(let k=1;k<=52;k++){add([k,k+1,(1n<<BigInt(k-1)).toString(16),k],2);if(k<52)add([k+1,2*(k+1),(3n<<BigInt(k-1)).toString(16),k],3);}
 for(const name of names("../",/^lift-.*\.json$/))for(const row of read("../"+name))add(row,4);
 if(index.size!==123488)throw Error("Input rectangle inventory changed: "+index.size);
 return [...index.values()];
}
function prepare(rules) {
 const by=new Map;for(const [k,h] of rules){const bit=1n<<BigInt(k-1);if(!by.has(bit))by.set(bit,[]);by.get(bit).push([k,BigInt("0x"+h)]);}
 let ruleParents=0n;for(const bit of by.keys())ruleParents|=bit;
 return (seeds,allowed,eligible,possible)=>{
  const ids=new Map,states=[],parents=[],positive=[];
  function add(m,p){if(ids.has(m)||!possible(m))return;ids.set(m,states.length);states.push(m);parents.push(p);}
  for(const m of seeds)add(m,null);
  for(let i=0;i<states.length;i++){const m=states[i];if(!(m&~allowed))positive.push(m);
   for(let z=m&ruleParents;z;){const bit=z&-z;z^=bit;const other=m^bit;
    for(const [k,child] of by.get(bit))if(!(other&child))add(other|child,[i,k,child]);}}
  return {positive,visited:states.length,recipe(m){let i=ids.get(m);const replacements=[];
   while(parents[i]){const [j,k,c]=parents[i];replacements.push([k,c.toString(16)]);i=j;}
   return {root:states[i].toString(16),replacements:replacements.reverse()};}};
 };
}
export function allRectangles() {
 const original=rawRectangles(),origMap=new Map(original.map(r=>[r.slice(0,3).join(","),r])),seen=new Set(origMap.keys()),out=[];
 const bounds=geometricDescendantBounds(read("../../strip-squares/low-52-augmented-input.json").rules,low),ctx={bounds,expand:prepare(bounds.retained)};
 function consume(rows,high){const res=expandRectangles(rows,ctx,seen),lookup=high?new Map(rows.map(r=>[r.slice(0,3).join(","),r])):origMap;
  for(const [u,v,h,root,replacements] of res.out){const seed=lookup.get([u,v,root].join(","));
   if(!seed)throw Error("Missing original rectangle");out.push([u,v,h,high?"higher":"lower",seed,replacements]);}}
 for(let i=0;i<original.length;i+=12000)consume(original.slice(i,i+12000),false);
 if(out.length!==218025)throw Error("Low closure changed: "+out.length);
 let higher=0;
 for(const name of names("../reducible/",/^coverage-\d+\.json$/)){const info=read("../reducible/"+name);
  for(let j=0;j<info.parts.length;j+=4){const rows=info.parts.slice(j,j+4).flatMap(q=>read("../reducible/"+q));higher+=rows.length;consume(rows,true);}}
 if(higher!==331393||out.length!==267082)throw Error("High closure changed: "+higher+"/"+out.length);
 return [...original,...out];
}
export function knownSquares() {
 const known=new Map;
 function add(h){if(known.has(h))return;let z=BigInt("0x"+h),area=0;
  while(z){const t=z&-z,k=t.toString(2).length;z^=t;area+=k*(k+1);}
  const s=Math.sqrt(area);if(!Number.isInteger(s))throw Error("Invalid square area");known.set(h,[s,s,h,"square"]);}
 for(const name of names("../../strip-squares/low52/",/^baseline-\d+\.json$/))for(const h of read("../../strip-squares/low52/"+name))add(h);
 for(const row of read("../../strip-squares/low52/strip-recipes.json"))add(row.mask);
 for(const row of read("../complete-low-substitutions.json").results)add(row.mask);
 for(const row of read("../quadrant-prefixes-through52.json").positive)add(typeof row==="string"?row:row.mask);
 for(const row of read("bands-square-recipes.json"))add(row[0]);
 if(known.size!==36783)throw Error("Expected 36783 known square inventories: "+known.size);return [...known.values()];
}
export function continuationCases(){
 const rows=[...read("../../strip-squares/low52/all-prefix-continuations.json").rows,
  ...read("../prefixes-through52.json").result.one_square_tails,...read("../quadrant-prefixes-through52.json").result.one_square_tails,...read("bands-prefix-tails.json")];
 const v=[...new Map(rows.map(t=>[t.side+","+t.remaining,t])).values()];
 if(v.length!==2422)throw Error("Expected 2422 distinct tails: "+v.length);return v;
}
export function matchComponents(cases,rows){
 const chunks=Math.ceil(cases.length/32),bits=Array.from({length:53},()=>new Uint32Array(chunks)),groups=Array.from({length:cases.length},()=>[]);
 for(let i=0;i<cases.length;i++){const m=BigInt("0x"+cases[i].remaining);for(let k=1;k<=52;k++)if(m&(1n<<BigInt(k-1)))bits[k][i>>5]|=1<<(i&31);}
 for(let j=0;j<rows.length;j++){const [u,v,h]=rows[j];let z=BigInt("0x"+h);const kk=[];
  while(z){const t=z&-z;kk.push(t.toString(2).length);z^=t;}if(!kk.length||kk.at(-1)>52)throw Error("Unresolved rectangle parent");
  const [k,...more]=kk;for(let b=0;b<chunks;b++){let x=bits[k][b];for(const l of more){x&=bits[l][b];if(!x)break;}
   while(x){const t=x&-x,i=b*32+31-Math.clz32(t);x^=t;if(u<=cases[i].side&&v<=cases[i].side)groups[i].push(j);}}}
 return groups;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
 const rectangles=allRectangles(),squares=knownSquares(),cases=continuationCases(),components=[...rectangles,...squares],pools=matchComponents(cases,components);
 console.log(JSON.stringify({rectangles:rectangles.length,squares:squares.length,cases:cases.length,compatible:pools.reduce((n,l)=>n+l.length,0)}));
}

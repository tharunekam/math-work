import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
import {coreFormula,resolutionSearch,validatePhysicalEdges,validateResolution,packCoreChains,unpackCoreChains} from "../../boundary/central_resolution.mjs";
const sha256 = data => createHash("sha256").update(data).digest("hex");
function crossingEdges(rightCore) {
  const bySupport = new Map();
  for(let step=1;3*step<90;step++){
    for(let start=0;start<45&&start+3*step<90;start++){
      if(start+3*step<45)continue;
      let support=0n,required=0n;
      for(let j=0;j<4;j++){
        const pos=start+j*step;
        if(pos<45)support|=1n<<BigInt(pos);
        else required|=1n<<BigInt(pos-45);
      }
      if((rightCore&required)!==required)continue;
      if(!bySupport.has(support))bySupport.set(support,{mask:Number(support),a:start,d:step});
    }
  }
  const all=[...bySupport.keys()];
  return all.filter(s=>!all.some(t=>s!==t&&(s&t)===t))
    .sort((a,b)=>Number(a-b)).map(s=>bySupport.get(s));
}
function writeDimacs(formula){
  return "p cnf "+formula.variables+" "+formula.rows.length+"\n"+
    formula.rows.map(row=>row.join(" ")+" 0\n").join("");
}
for (const id of ["r32588899680539","r23779921756443","e32588899680539","e23779921756443","d32584605761851","d32588899680571"]) {
  const record=JSON.parse(readFileSync(new URL("./data/"+id+".json",import.meta.url)));
  const edges=crossingEdges(BigInt(record.core));
  if (JSON.stringify(edges)!==JSON.stringify(record.edges)) throw Error("Geometric origin mismatch");
  validatePhysicalEdges(record.core,edges);
  const formula=coreFormula(edges,45,record.demand);
  for (const word of record.completions) {
    const row=[];
    for(let i=0;i<45;i++)if((BigInt(word)>>BigInt(i))&1n)row.push(-i-1);
    if(row.length!==record.demand)throw Error("Population mismatch");
    formula.rows.push(row);
  }
  const raw=readFileSync(new URL("./data/"+id+".varints",import.meta.url));
  if (sha256(writeDimacs(formula))!==record.dimacs_sha256 || sha256(raw)!==record.sha256 || raw.length!==record.bytes) throw Error("Source identity mismatch");
  const checked=validateResolution(formula,unpackCoreChains(raw));
  for(const [name,value] of Object.entries(checked))if(JSON.stringify(value)!==JSON.stringify(record[name]))throw Error("Resolution result mismatch for "+name);
  if(process.argv.includes("--regenerate")) {
    const search=resolutionSearch(formula,80000);
    if(!search.chains || sha256(packCoreChains(search.chains))!==record.sha256)throw Error("Independent regeneration differs");
  }
  console.log(JSON.stringify({id,...checked}));
}

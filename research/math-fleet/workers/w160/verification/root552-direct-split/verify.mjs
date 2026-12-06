import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";

export function verify(poly, tri, facets, permutations, proof) {
  function require(ok, note) { if (!ok) throw new Error(note); }
  const origins = tri.simplices[552], points = poly.vertices;
  const g = permutations.automorphisms[2];
  const graph = poly.graphs.find(row => row.key === poly.target);
  const edgeKey = (x,y) => [Math.min(x,y), Math.max(x,y)].join(",");
  const edges = new Set(graph.edges.map(([s,t])=>edgeKey(s,t)));
  require(g.length === 10 && new Set(g).size === 10 && g.every((k,i)=>g[k]===i), "permutation");
  require(graph.edges.every(([s,t])=>edges.has(edgeKey(g[s],g[t]))), "graph invariance");
  function packed(id) {
    return tri.simplices[id].map(v=>points[v].reduce((s,n,i)=>s+(BigInt(n*256)<<BigInt(14*i)),0n).toString());
  }
  function arrayLine(name) {
    const line=proof.split("\n").find(s=>s.startsWith("private def "+name+" : Array "));
    require(line,"definition "+name);return line.split(" := ")[1];
  }
  function equal(x,y) {return JSON.stringify(x)===JSON.stringify(y);}
  function dot(f,v) {return f.reduce((s,n,j)=>s+BigInt(n)*BigInt(v[j]),0n);}
  require(arrayLine("rootWeights")==="#["+packed(552).join(", ")+"]","root vertices");
  let integerRows=0, integerCoordinates=0, facetChecks=0;
  const original=origins.map(i=>points[i]);
  const scaledPoint=(left,right)=>original[3].map((z,i)=>left*z+right*original[6][i]);
  const p=scaledPoint(1,2),q=scaledPoint(1,4);
  const segments=[[592,original[3],p],[591,p,q],[586,q,original[6]]];
  const special={592:{8:{3:2,6:-1}},591:{7:{3:-4,6:2},9:{3:4,6:-1}},586:{4:{3:-4,6:1}}};
  for(const [donor,v1,v2] of segments) {
    const D=donor===586?1n:2n;
    const m=JSON.parse(arrayLine("coefficients"+donor).replaceAll("#",""));
    require(m.length===10&&m.every(row=>row.length===10&&row.every(Number.isSafeInteger)),"matrix dimensions");
    require(arrayLine("donor"+donor)==="#["+packed(donor).join(", ")+"]","donor vertices");
    const donorPoints=tri.simplices[donor].map(i=>points[i]);
    for(let i=0;i<10;i++){
      require(m[i].reduce((s,n)=>s+BigInt(n),0n)===D,"row sum");integerRows++;
      for(let j=0;j<10;j++) {
        const expected=D*BigInt(original[i][g[j]]);
        const actual=m[i].reduce((acc,v,k)=>acc+BigInt(v)*BigInt(donorPoints[k][j]),0n);
        require(actual===expected,"signed affine identity");integerCoordinates++;
      }
    }
    for(let k=0;k<10;k++){
      const col=m.map(row=>row[k]),template=special[donor][k];
      if(template)require(equal(col,Array.from({length:10},(_,i)=>template[i]??0)),"exceptional column");
      else require(col.every(v=>v>=0),"ordinary nonnegative column");
    }
    const region=original.slice();region[3]=v1;region[6]=v2;
    for(const w of region)for(const f of facets[donor]){
      require(dot(f,g.map(i=>w[i]))>=0n,"subsimplex outside donor");facetChecks++;
    }
  }
  require(proof.includes("W160TenRoot592.sparse_root")&&proof.includes("W160TenRoot591.sparse_root")&&proof.includes("W160TenRoot586.sparse_root"),"donor proof dependencies");
  return {root:552, vertices:origins, common_action:2, axis:[3,6], fractions:["2/3","4/5"], donors:[592,591,586], signed_row_sum_checks:integerRows, signed_coordinate_checks:integerCoordinates, independent_facet_checks:facetChecks};
}

const here=path.dirname(fileURLToPath(import.meta.url));
const input=process.argv[2]||path.resolve(here,"../../vega16/ten");
const pinned={"polytope.json":"147a8b576d5cbc480925b2a558ae83a712ed0213","triangulation.json":"6d0564e4551d907108e911253a353e72c5e126cd","simplex-facet-forms.json":"a237ba689b65acecc41546db4054c552ceeaf428","symmetry-cover.json":"c2b2e41b0fa9129d574473b3a656ee2cac879ec6"};
function loadPinned(name) {
  const data=fs.readFileSync(path.join(input,name));
  const git=createHash("sha1").update("blob "+data.length+"\0").update(data).digest("hex");
  if(git!==pinned[name])throw Error("immutable input SHA mismatch: "+name);
  return JSON.parse(data);
}
const result=verify(...Object.keys(pinned).map(loadPinned),fs.readFileSync(path.join(here,"Root552.lean"),"utf8"));
console.log(JSON.stringify(result,null,2));

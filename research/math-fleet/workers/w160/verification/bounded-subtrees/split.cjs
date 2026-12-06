'use strict';
const fs = require('node:fs');
const path = require('node:path');
const { makeRoot, parsePacket } = require('./original-emitter.cjs');

function splitTree(id,tree,points,edges,makeRoot){
  const rootName="Root"+id, namespace="W160Ten"+rootName;
  const modules=[],joins=[],pieces=[];
  function weightRow(vertices){
    return "#["+vertices.map(v=>v.reduce((total,d,x)=>total+(BigInt(d)<<(14n*BigInt(x))),0n)).join(", ")+"]";
  }
  function descend(node,vertices,path){
    const suffix=String(id)+"Slice"+pieces.length;
    const candidate=makeRoot(suffix,node,vertices,edges);
    if(candidate.leaves<=12 && (candidate.halves<=210 || candidate.leaves===1)){
      const name="Root"+suffix, prefix="W160Ten"+name;
      const weights=candidate.internal?"cell"+(candidate.internal-1):"weights0";
      modules.push([name,candidate.source]);
      pieces.push({name,path,leaves:candidate.leaves,halves:candidate.halves});
      return {weights:prefix+"."+weights,proof:prefix+".sparse_root",leaves:candidate.leaves};
    }
    const [i,j]=node.edge;
    const mid=vertices[i].map((x,k)=>(x+vertices[j][k])/2);
    if(!mid.every(Number.isSafeInteger))throw Error("unrepresentable midpoint");
    const left=vertices.slice(),right=vertices.slice();left[j]=mid;right[i]=mid;
    const first=descend(node.children[0],left,path+"0");
    const second=descend(node.children[1],right,path+"1");
    const leaves=first.leaves+second.leaves;
    const weights=path===""?"cell"+(leaves-2):"joinCell"+joins.length;
    const proof="good"+weights;
    joins.push([
      "def "+weights+" : Array ℕ := "+weightRow(vertices),
      "private theorem "+proof+" : Good "+weights+" :=",
      "  glue _ "+first.weights+" "+second.weights+" "+j+" "+i+" (by decide) (by decide +kernel)",
      "    (by decide +kernel) "+first.proof+" "+second.proof,
      ""
    ].join("\n"));
    return {weights,proof,leaves};
  }
  const body=descend(tree,points,"");
  const target=body.leaves===1?"weights0":"cell"+(body.leaves-2);
  const lines=pieces.map(p=>"import "+p.name);
  lines.push("","namespace "+namespace,"open W160TenCover","","local instance : W160TenPacket.Catalogue := ⟨#[]⟩","",
    "set_option maxRecDepth 64000","set_option maxHeartbeats 0","",""+joins.join("\n"));
  if(body.weights!==target)lines.push("def "+target+" : Array ℕ := "+body.weights,"");
  lines.push("theorem sparse_root : Good "+target+" := "+body.proof,"","end "+namespace,"");
  modules.push([rootName,lines.join("\n")]);
  return {modules,pieces,leaves:body.leaves};
}

function comparePackets(original,partition,id){
 function rows(text){
   const bankLine=text.match(/private def halfCatalogue[^\n]*:= #\[(.*)\]/);
   if(!bankLine)throw Error("missing half catalogue");
   const pairs=s=>[...s.matchAll(/\((\d+), (\d+)\)/g)].map(m=>[m[1],m[2]]);
   const bank=pairs(bankLine[1]);
   const weights=[...text.matchAll(/^def weights(\d+) : Array ℕ := (#\[[^\n]+\])$/gm)].map(m=>m[2]);
   const pols=[...text.matchAll(/^private def policies(\d+) : List \(ℕ × ℕ\) := \[([^\n]*)\]$/gm)];
   if(weights.length!==pols.length)throw Error("unmatched leaf");
   return pols.map((m,n)=>{if(+m[1]!==n)throw Error("leaf order");const signature=pairs(m[2]).map(([mass,word])=>{
     let x=BigInt(word);const selected=[];
     for(let i=0;i<10;i++){let q=Number(x%262144n);if(!bank[q])throw Error("missing index");selected.push(bank[q]);x/=262144n}
     if(x!==0n)throw Error("extra selectors");
     return [mass,selected];
   });return [weights[n],signature]});
 }
 const originalRows=rows(original), allRows=partition.modules.slice(0,-1).flatMap(pair=>rows(pair[1]));
 if(JSON.stringify(originalRows)!==JSON.stringify(allRows))throw Error("modular terminal policies or weights differ");
 const rootCell=originalRows.length>1?"cell"+(originalRows.length-2):"weights0";
 function arrayOf(s,name){const mark="def "+name+" : Array ℕ := ";const line=s.split("\n").find(l=>l.startsWith(mark));if(!line)throw Error("root array absent");return line.slice(mark.length)}
 const wrapper=partition.modules.at(-1)[1],expected=arrayOf(original,rootCell);
 if(!wrapper.includes("theorem sparse_root : Good "+rootCell+" :="))throw Error("target appears different");
 const bound=arrayOf(wrapper,rootCell);
 if(bound.startsWith("#[")){if(bound!==expected)throw Error("root packet differs")}else{
   if(partition.pieces.length!==1)throw Error("unexpected whole-tree alias");
   const name=bound.split(".").at(-1);if(arrayOf(partition.modules[0][1],name)!==expected)throw Error("root singleton differs");
 }
 const joins=[...wrapper.matchAll(/^  glue _ /gm)].length;
 if(joins!==partition.pieces.length-1)throw Error("missing joins");
 return {root:id,terminals:originalRows.length,ordered_policy_rows:originalRows.reduce((s,row)=>s+row[1].length,0),
   equivalent_selector_bank_entries:originalRows.reduce((s,row)=>s+10*row[1].length,0),
   assembly_joins:joins,submodules:partition.pieces.length,canonical_root:rootCell};
}

function main() {
  const [geometry, packet, rootText, out] = process.argv.slice(2);
  if (!/^(0|[1-9]\d*)$/.test(rootText) || !out) throw Error('expected geometry, exact packet, simplex ID and output directory');
  const id = Number(rootText);
  const poly = JSON.parse(fs.readFileSync(path.join(geometry, 'polytope.json'),'utf8'));
  const tri = JSON.parse(fs.readFileSync(path.join(geometry, 'triangulation.json'),'utf8'));
  const tree = parsePacket(fs.readFileSync(packet,'utf8'))[id];
  const graph = poly.graphs.find(g => g.key === poly.target);
  if (!graph || poly.scale !== 60 || !tree || !tri.simplices[id]) throw Error('unbound geometry');
  const points = tri.simplices[id].map(v => poly.vertices[v].map(q => 256*q));
  const original = makeRoot(id,tree,points,graph.edges);
  const output = splitTree(id,tree,points,graph.edges,makeRoot);
  const audit = comparePackets(original.source,output,id);
  for (const [name,source] of output.modules) fs.writeFileSync(path.join(out,name+'.lean'),source);
  process.stdout.write(JSON.stringify({audit,pieces:output.pieces,order:output.modules.map(m=>m[0])})+'\n');
}
if (require.main === module) main();

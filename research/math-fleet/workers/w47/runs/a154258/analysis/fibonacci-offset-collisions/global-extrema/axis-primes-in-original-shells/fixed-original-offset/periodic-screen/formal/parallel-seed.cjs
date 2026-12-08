function parallelSeed(generated){
 const {modules,order,stats}=generated;
 let boundaries="import SeedKernel\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace A154258.AxisDoubling.Seed\n\n";
 const out={},cons=order.filter(x=>x.startsWith("CertifiedAxisChunk"));
 for(const mod of cons){let body=modules[mod+".lean"],defs=body.split("\n").filter(s=>s.startsWith("def labels"));
 if(mod===cons[0]){boundaries+=defs[0]+"\n";body=body.replace(defs[0]+"\n","")}
 const last=defs.at(-1);boundaries+=last+"\n";body=body.replace(last+"\n","").replace(/^import [^\n]+/,"import SeedBoundaries");out[mod+".lean"]=body}
 boundaries+="\nend A154258.AxisDoubling.Seed\n";out["SeedBoundaries.lean"]=boundaries;
 out["CertifiedAxisSeed.lean"]=modules["CertifiedAxisSeed.lean"].replace(/^import [^\n]+/,cons.map(k=>"import "+k).join("\n"));
 return {modules:out,order:["SeedBoundaries",...order],stats}
}
module.exports={parallelSeed};

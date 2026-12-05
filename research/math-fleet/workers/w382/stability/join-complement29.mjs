// Verify disjointness, assigned ranges and physical witnesses for the 64 complementary shards.
import {readFileSync,writeFileSync} from "node:fs";
import {join} from "node:path";
const [directory,output]=process.argv.slice(2);
const geometry=JSON.parse(readFileSync(new URL("./complement-33.json",import.meta.url)));
const parts=Array.from({length:64},(_,i)=>JSON.parse(readFileSync(join(directory,"part-"+i+".json"))));
const histogram={};let profiles=0,nodes=0,extensions=0;
for(const [i,q] of parts.entries()){
 if(q.outside!==29||q.part!==i||q.shard_bits!==6||q.masks!==Object.values(q.extension_histogram).reduce((a,b)=>a+b,0))throw Error("shard mismatch");
 if(!/^[0-9a-f]{64}$/.test(q.decimal_catalogue_sha256))throw Error("missing catalogue digest");
 if(q.masks&&q.maximum_total!==29+Math.max(...Object.keys(q.extension_histogram).map(Number)))throw Error("maximum mismatch");
 if(!q.masks&&(q.maximum_total!==null||q.attaining_extensions.length))throw Error("empty maximum");
 for(const [m,inside] of q.attaining_extensions){
  const outside=geometry.outside.filter((_,j)=>Math.floor(m/2**j)%2);
  const chosen=new Set([...outside,...inside.map(j=>geometry.witness[j])]);
  if(outside.length!==29||chosen.size!==q.maximum_total||Math.floor(m/2**44)!==i)throw Error("invalid representative");
  for(const a of chosen)for(const b of chosen)if(b>a&&chosen.has(2*b-a)&&chosen.has(3*b-2*a))throw Error("physical progression");
 }
 profiles+=q.masks;nodes+=q.classification_nodes;extensions+=q.extension_nodes;
 for(const [j,v] of Object.entries(q.extension_histogram))histogram[j]=(histogram[j]||0)+v;
}
const max=Math.max(...Object.keys(histogram).map(Number));
const result={outside:29,complete_profiles:profiles,classification_nodes:nodes,extension_nodes:extensions,
 verified_shards:64,maximum_inside_witness:max,extension_histogram:histogram,parts,formal_kernel:false,maximum_total:29+max};
writeFileSync(output,JSON.stringify(result)+"\n");
console.log(JSON.stringify({...result,parts:undefined}));
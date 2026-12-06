import {readFileSync,existsSync} from "node:fs";
import {weightedTree} from "../finite-next/generate-priced.mjs";

function transportedSource139(label,seven,plan,witness,makeWeighted,loadOriginal) {
 const mod=(n,p)=>(n%p+p)%p, source=[0,+label[0],+label[1],seven],key=source.slice(1).join("-"),width=witness.length+1,cache=new Map(),report=[];
 const reps=new Set(plan.representatives),links=new Map(plan.transports.map(z=>[z.target,z]));
 function getNode(label){
   if(cache.has(label))return cache.get(label);
   const rs=[0,...label.split("-").map(Number)],group=rs.slice(1,3).join(""),prior=loadOriginal(group,rs[3]);let node;
   if(prior) {
     if(prior.profile.join()!==rs.slice(0,4).join()||prior.length!==width)throw Error("unrelated source piece");
     if(prior.tree.prime===11)node=prior.tree.children[rs[4]];
     else if(prior.tree.type==="weights")node={type:"weights",sites:prior.tree.sites.filter(([n])=>n%11!==rs[4])};
     else throw Error("unexpected fixed-seven source shape");
   }else{
     const sites=Array.from({length:width},(_,i)=>i+1).filter(n=>rs.every((r,i)=>n%witness.primes[i]!==r));
     node=makeWeighted(sites,witness.primes.slice(5));
   }
   cache.set(label,node);return node;
 }
 function mapNode(tree,sgn,k) {
   if(tree.type==="weights")return {type:"weights",sites:tree.sites.map(([n,w])=>[sgn*n+k,w]).sort((a,b)=>a[0]-b[0])};
   const p=tree.prime;if(tree.children.length!==p)throw Error("incomplete residue split");
   return {prime:p,children:Array.from({length:p},(_,t)=>mapNode(tree.children[mod(sgn*(t-k),p)],sgn,k))};
 }
 const children=[];
 for(let r=0;r<11;r++){
   const target=key+"-"+r,edge=links.get(target);
   if(!edge&&!reps.has(target))throw Error("uncovered modulo-eleven partition");
   if(edge){children.push(mapNode(getNode(edge.source),edge.sign,edge.shift));report.push({source:edge.source,target,sign:edge.sign,shift:edge.shift});}
   else{children.push(getNode(target));report.push({source:target,target,sign:1,shift:0});}
 }
 return {data:{cutoff:witness.cutoff,length:width,profile:source,tree:{prime:11,children}},transfers:report,distinct_inputs:cache.size};
}

const [label, residue, flag] = process.argv.slice(2);
if (!/^[0-2][0-4]$/.test(label) || !/^[0-6]$/.test(residue) || (flag && flag !== "--from-sealed")) {
  throw Error("expected residues modulo 3, 5 and 7 and an optional --from-sealed");
}
const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url)));
const witness = read("./witness139.json"), plan = read("./alignment-eleven.json");
const get = (group, seven) => {
  if (!flag) return null;
  const path = new URL("./pieces/" + group + "-" + seven + ".json", import.meta.url);
  return existsSync(path) ? JSON.parse(readFileSync(path)) : null;
};
const result = transportedSource139(label,+residue,plan,witness,weightedTree,get);
process.stdout.write(JSON.stringify(result.data) + "\n");

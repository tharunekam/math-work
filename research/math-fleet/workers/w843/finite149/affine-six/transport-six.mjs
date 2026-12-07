import {readFileSync,writeFileSync} from "node:fs";
import {pathToFileURL} from "node:url";

function move(tree,sign,shift) {
  if(tree.prime===undefined)return {type:"weights",sites:tree.sites
    .map(([n,w])=>[sign*n+shift,w]).sort(([a],[b])=>a-b)};
  const p=tree.prime;
  return {prime:p,children:Array.from({length:p},(_,r)=>
    move(tree.children[((sign*(r-shift))%p+p)%p],sign,shift))};
}

/** Partial inputs and outputs name a six-prime residue class, including parity zero implicitly. */
export function reuseSix(plan, original, arms) {
  const minima=new Map(), directed=new Map(plan.transports.map(t=>[t.target,t]));
  for(let i=0;i<plan.minimal_classes.length;i++)
    for(const label of plan.minimal_classes[i])minima.set(label,plan.representatives[i]);
  const sourceProofs=new Map();
  for(const [label,subtree] of Object.entries(arms)){
    const source=minima.get(label);
    if(!source||sourceProofs.has(source))continue;
    if(source===label){sourceProofs.set(source,subtree);continue;}
    const edge=directed.get(label);
    if(edge.source!==source)throw Error("minimal-class transport differs");
    sourceProofs.set(source,move(subtree,edge.sign,-edge.sign*edge.shift));
  }
  const partial={},completed={},origins={};
  for(const parent of original.representatives){
    const children=[];
    for(let residue=0;residue<13;residue++){
      const label=parent+"-"+residue,existing=arms[label],edge=directed.get(label);
      if(existing){children[residue]=existing;continue;}
      const source=edge?.source??label,proto=sourceProofs.get(source);
      if(!proto)continue;
      const leaf=edge?move(proto,edge.sign,edge.shift):proto;
      partial[label]=leaf;origins[label]=source;children[residue]=leaf;
    }
    if(Array.from({length:13},(_,i)=>Boolean(children[i])).every(Boolean))
      completed[parent]={cutoff:149,length:432,profile:[0,...parent.split("-").map(Number)],tree:{prime:13,children}};
  }
  return {sourceProofs:sourceProofs.size,partial,completed,origins};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
  const [five,six,output,...inputs]=process.argv.slice(2);
  if(!inputs.length)throw Error("expected two plans, output, and original certificates");
  const arms={};
  for(const f of inputs){
    const data=JSON.parse(readFileSync(f,"utf8"));
    if(data.profile.length!==5||data.tree.prime!==13||data.tree.children.length!==13)
      throw Error("expected a complete original source split modulo 13");
    for(let i=0;i<13;i++)arms[data.profile.slice(1).join("-")+"-"+i]=data.tree.children[i];
  }
  const result=reuseSix(JSON.parse(readFileSync(six,"utf8")),JSON.parse(readFileSync(five,"utf8")),arms);
  writeFileSync(output,JSON.stringify(result)+"\n");
}

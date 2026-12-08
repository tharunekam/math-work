"use strict";
function generateInherited(donor, fragment, selected, codec) {
  const low="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def wordBucket0";
  const i=donor.indexOf(low),j=donor.indexOf("end OMA.Erdos142.Omission",i);
  if(i<0||j<0||donor.indexOf(low,i+1)>=0)throw Error("could not isolate primary certificate dictionary");
  const digits="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function positiveInteger(raw) {
    const bytes=[];
    for(let p=0;p<raw.length;p+=4) {
      const a=digits.indexOf(raw[p]),b=digits.indexOf(raw[p+1]),c=digits.indexOf(raw[p+2]),d=digits.indexOf(raw[p+3]);
      if(a<0||b<0)throw Error("invalid base64");
      bytes.push(a*4+(b>>4));if(c>=0)bytes.push((b&15)*16+(c>>2));if(d>=0)bytes.push((c&3)*64+d);
    }
    let n=1n;
    for(let k=bytes.length-1;k>=0;k--)n=(n<<8n)+BigInt(bytes[k]);
    return n.toString();
  }
  function depth(tree){return tree[0]===2?1+Math.max(...tree[3].map(depth)):1;}
  const definitions=[fragment],cores=new Map(),members=selected.byWord.slice().sort((a,b)=>a[0]-b[0]);
  let digitCount=0,maxFuel=0;
  for(const [w,payload] of selected.proofs) {
    const h=depth(codec.decodeTree(payload)),packed=positiveInteger(payload),name="sharedProof"+w;
    maxFuel=Math.max(h,maxFuel);digitCount+=packed.length;cores.set(w,name);
    definitions.push("set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def "+name+" : ProvedWord :=\n  fromEntry ⟨"+w+", "+h+", "+packed+"⟩ (by decide +kernel)\n");
  }
  if(members.length!==2892||new Set(members.map(x=>x[0])).size!==2892)throw Error("incomplete 23-point enumeration");
  function isSubset(big,small){return ((big%32768)&(small%32768))===small%32768 && (Math.floor(big/32768)&Math.floor(small/32768))===Math.floor(small/32768);}
  let items=[];
  for(let k=0;k<members.length;k+=8) {
    const rows=members.slice(k,k+8),name="inheritedWords"+k,entries=[];
    for(const [w,c] of rows){if(!cores.has(c)||!isSubset(w,c))throw Error("uncertified word "+w);entries.push("    ⟨"+w+", "+cores.get(c)+"⟩");}
    definitions.push("set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def "+name+" : Dictionary :=\n  inheritedBucket [\n"+entries.join(",\n")+"\n  ] (by decide +kernel)\n");
    items.push({name,first:rows[0][0]});
  }
  let level=0;
  while(items.length>1) {
    const next=[];
    for(let k=0;k<items.length;k+=2){
      const a=items[k],b=items[k+1];if(!b){next.push(a);continue;}
      const name="inheritedBranch"+level+"_"+k;
      definitions.push("private def "+name+" : Dictionary := fork "+b.first+" "+a.name+" "+b.name+"\n");
      next.push({name,first:a.first});
    }
    items=next;level++;
  }
  definitions.push("def completeCatalogue : Dictionary := "+items[0].name+"\n");
  const source=donor.slice(0,i)+definitions.join("\n")+"\n"+donor.slice(j);
  return {source,settings:{rank:23,total_words:members.length,distinct_physically_checked_cores:cores.size,
    inherited_words:members.filter(([w,c])=>w!==c).length,buckets:Math.ceil(members.length/8),levels:level,
    proof_numeral_digits:digitCount,maximum_fuel:maxFuel,characters:source.length}};
}
module.exports={generateInherited};
if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path");
  const [primary,fragment,archive,out]=process.argv.slice(2);
  const read=p=>fs.readFileSync(p,"utf8"),rows=p=>read(p).trim().split("\n").map(JSON.parse);
  const proofs=fs.readdirSync(archive).filter(f=>/^certificates-\d+\.jsonl$/.test(f)).flatMap(f=>rows(path.join(archive,f)));
  const byWord=rows(path.join(archive,"word-to-core.jsonl"));
  const result=generateInherited(read(primary),read(fragment),{proofs,byWord},require("../../packed-tree.cjs"));
  fs.writeFileSync(out,result.source);console.log(JSON.stringify(result.settings));
}
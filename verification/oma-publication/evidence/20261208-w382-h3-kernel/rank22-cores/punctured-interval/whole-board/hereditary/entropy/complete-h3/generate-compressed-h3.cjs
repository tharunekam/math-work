"use strict";
function buildCompressed(donor,physical,inherit,compressed,selection,codec,entropy) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const pairs=selection.proofs.slice().sort((a,b)=>a[0]-b[0]);
  const words=selection.byWord.slice().sort((a,b)=>a[0]-b[0]);
  const model=entropy.train(pairs,codec,"frequency"),write=entropy.writer(model);
  function bitsToHex(count,text) {
    let number=1n;
    for(let i=count-1;i>=0;i--){const z=alphabet.indexOf(text[Math.floor(i/6)])>>(5-i%6)&1;number=2n*number+BigInt(z);}
    let n=number;
    for(let i=0;i<count;i++){
      const z=alphabet.indexOf(text[Math.floor(i/6)])>>(5-i%6)&1;
      if(Number(n&1n)!==z)throw Error("Lean integer encoding mismatch");n>>=1n;
    }
    if(n!==1n)throw Error("missing sentinel");return "0x"+number.toString(16);
  }
  function depth(t){return t[0]===2?1+Math.max(...t[3].map(depth)):1;}
  const showBook=b=>"⟨["+b.countByDepth.slice(1).join(",")+"], #["+b.symbols.join(",")+"]⟩";
  const book="private def physicalAlphabet : TreeAlphabet :=\n  ⟨#["+model.ids.join(",")+"],\n  "+model.books.map(showBook).join(",\n  ")+"⟩\n";
  const params="set_option maxRecDepth 131072\nset_option maxHeartbeats 0\n";
  let digits=0,bits=0,fuel=0;
  const proofs=[],index=new Map(),stats=[];
  pairs.forEach(([word,raw],i)=>{
    const orig=codec.decodeTree(raw),height=depth(orig),[count,text]=write(orig),hex=bitsToHex(count,text);
    const again=entropy.read(model,count,text);
    if(depth(again)!==height)throw Error("changed proof depth");
    proofs.push("private def core"+i+" : ProvedWord := compactCore physicalAlphabet ⟨"+word+", "+height+", "+hex+"⟩ (by decide +kernel)");
    index.set(word,i);stats.push([i,word,count,height]);digits+=hex.length-2;bits+=count;fuel=Math.max(fuel,height);
  });
  let leaves=[];
  for(let i=0;i<words.length;i+=8){
    const arr=words.slice(i,i+8),coreIds=new Set();
    for(const [w,c] of arr){
      if(!index.has(c)||((w%32768)&(c%32768))!==c%32768||(Math.floor(w/32768)&Math.floor(c/32768))!==Math.floor(c/32768))
        throw Error("missing hereditary bound");
      coreIds.add(index.get(c));
    }
    leaves.push({first:arr[0][0],text:"(sharedBounds ["+[...coreIds].map(n=>"core"+n).join(",")+"])"});
  }
  const nLeaves=leaves.length;
  while(leaves.length>1){
    const next=[];for(let i=0;i<leaves.length;i+=2){
      const a=leaves[i],b=leaves[i+1];
      next.push(b?{first:a.first,text:"(fork "+b.first+"\n"+a.text+"\n"+b.text+")"}:a);
    }
    leaves=next;
  }
  const tag="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\nprivate def wordBucket0";
  const lo=donor.indexOf(tag),hi=donor.indexOf("end OMA.Erdos142.Omission",lo);
  if(lo<0||hi<0)throw Error("unknown primary H3 dictionary");
  const section=inherit+"\n"+compressed+"\n"+params+"\n"+book+"\n";
  const all=donor.slice(0,lo)+section+proofs.join("\n")+"\n\ndef completeCatalogue : Dictionary :=\n"+leaves[0].text+"\n\n"+donor.slice(hi);
  const catalogueStart=donor.indexOf("namespace OMA.Erdos142.Omission\n\ndef readAPs");
  if(catalogueStart<0)throw Error("core catalogue declarations absent");
  const small=stats.slice().sort((a,b)=>a[2]-b[2]),pick=[small[0],small.find(x=>x[0]!==small[0][0]&&x[3]>=4),small.find(x=>x[0]!==small[0][0]&&x[3]>=7)];
  const smoke=physical+"\n"+donor.slice(catalogueStart,lo)+section+pick.map(x=>proofs[x[0]].replace("private def core"+x[0],"def exampleCore"+x[0])+"\n#print axioms OMA.Erdos142.Omission.exampleCore"+x[0]).join("\n")+"\nend OMA.Erdos142.Omission\n";
  return {source:all,smoke,report:{word_count:words.length,physical_cores:pairs.length,leaves:nLeaves,
    shared_words:words.filter(([w,c])=>w!==c).length,model_symbols:model.ids.length,encoded_bits:bits,hex_digits:digits,
    max_fuel:fuel,smoke_examples:pick,source_characters:all.length}};
}
module.exports={buildCompressed};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const [primary,physical,inherit,compressed,dir,out,smoke]=process.argv.slice(2),read=p=>fs.readFileSync(p,"utf8");
  const rows=p=>read(p).trim().split("\n").map(JSON.parse);
  const proofs=fs.readdirSync(dir).filter(f=>/^certificates-\d+\.jsonl$/.test(f)).flatMap(f=>rows(path.join(dir,f)));
  const byWord=rows(path.join(dir,"word-to-core.jsonl"));
  const r=buildCompressed(...[primary,physical,inherit,compressed].map(read),{proofs,byWord},require("../../../../packed-tree.cjs"),require("../tree-codec.cjs"));
  fs.writeFileSync(out,r.source);fs.writeFileSync(smoke,r.smoke);console.log(JSON.stringify(r.report));
}
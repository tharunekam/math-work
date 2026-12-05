"use strict";
const fs=require("node:fs"),{Reader,unbase64}=require("./47-replay.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
function book(freq){
  const nodes=Array.from(freq,([symbol,weight])=>({symbol,weight,first:symbol})),ordered=[];
  while(nodes.length>1){
    nodes.sort((a,b)=>a.weight-b.weight||a.first-b.first);
    const a=nodes.shift(),b=nodes.shift();
    nodes.push({a,b,weight:a.weight+b.weight,first:Math.min(a.first,b.first)});
  }
  function visit(t,n){
    if(t.symbol!==undefined)ordered.push([Math.max(1,n),t.symbol]);
    else{visit(t.a,n+1);visit(t.b,n+1);}
  }
  visit(nodes[0],0);ordered.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const counts=Array(ordered[ordered.length-1][0]).fill(0),symbols=[],codes=new Map();
  let value=0,previous=0;
  for(const [length,s] of ordered){
    value*=2**(length-previous);codes.set(s,[value,length]);counts[length-1]++;symbols.push(s);value++;previous=length;
  }
  return {counts,symbols,codes};
}
function natBytes(bytes){
  const words=[];
  for(let i=0;i<bytes.length;i+=512){
    const h=Buffer.from(bytes.subarray(i,i+512)).reverse().toString("hex").replace(/^0+/,"")||"0";
    words.push("(.word 0x"+h+")");
  }
  function tree(xs){return xs.length===1?xs[0]:"(.branch "+tree(xs.filter((_,i)=>i%2===0))+" "+tree(xs.filter((_,i)=>i%2===1))+")";}
  return tree(words);
}
if(require.main===module){
  const [source,globalFile,output]=process.argv.slice(2);
  const packet=JSON.parse(fs.readFileSync(source)),global=JSON.parse(fs.readFileSync(globalFile));
  const reader=new Reader(packet),stack=[[start,null]],tags=[],freq=new Map();
  while(stack.length){
    const [st,parent]=stack.pop(),w=reader.step(st,parent);
    if(!w.terminal){
      let tag;
      if(BigInt(w.z)===BigInt(st.b)+1n)tag=0;
      else if(BigInt(w.z)===BigInt(w.H))tag=1;
      else if(parent!==null&&BigInt(w.z)===BigInt(parent))tag=2;
      else{
        if(!w.children.length||BigInt(w.children[w.children.length-1].b)+1n!==BigInt(w.z))throw Error("Unsupported cutoff");
        tag=2+w.children.length;
      }
      tags.push(tag);freq.set(tag,(freq.get(tag)||0)+1);
    }
    for(let j=w.children.length-1;j>=0;j--)stack.push([w.children[j],w.z]);
  }
  const {counts,symbols,codes}=book(freq),packed=[],prefix=[0];let word=0,used=0,bits=0;
  for(const tag of tags){
    const [value,length]=codes.get(tag);
    for(let b=length-1;b>=0;b--){word=2*word+((value>>b)&1);if(++used===8){packed.push(word);word=0;used=0;}}
    bits+=length;prefix.push(bits);
  }
  if(used)packed.push(word<<(8-used));
  const cut=Buffer.from(packed),sparse=Buffer.from(unbase64(packet.sparse));
  const meta={format:"W114-degree-v1",cut_bytes:cut.length,cut_bits:bits,sparse_bytes:sparse.length,counts,symbols,
    nonterminals:tags.length,root:global.root,cut_start_end:global.chunks.map(c=>[c.id,prefix[c.begin.index],prefix[c.end.index]])};
  const lean="import MathFleet.W114.Stream47\n\nnamespace MathFleet.W114.Branch47Data\nopen MathFleet.W114.Stream47\n\n"+
    "def packet : Packet :=\n  ⟨"+natBytes(cut)+",\n   "+natBytes(sparse)+","+sparse.length+",⟨["+
    counts+"],#["+symbols+"]⟩,⟨[],#[]⟩,⟨[],#[]⟩⟩\n\nend MathFleet.W114.Branch47Data\n";
  fs.writeFileSync(output+".lean",lean);fs.writeFileSync(output+"-cursors.json",JSON.stringify(meta)+"\n");
  console.log(JSON.stringify({nonterminals:tags.length,cut_bits:bits,sparse_bytes:sparse.length,source_bytes:Buffer.byteLength(lean)}));
}

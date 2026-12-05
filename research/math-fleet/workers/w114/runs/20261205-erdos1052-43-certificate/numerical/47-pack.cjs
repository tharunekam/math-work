"use strict";
const fs=require("node:fs"),lib=require("./high_horizon.cjs"),{search}=require("./high47.cjs");
const {plan,direct}=require("./compact47.cjs"),{encode,base64}=require("./47-codec.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
const stack=[{st:start,parentZ:null}],tr=[],ex=[];
let total=0;
while(stack.length){
  const {st,parentZ}=stack.pop(),w=search(st);if(!w)throw Error("No certificate at "+JSON.stringify(st));
  ++total;if(w.terminal)continue;
  const p=plan(st,w,lib),idx=tr.length;
  tr.push([p.degree,p.rank,direct(st,w,lib.K,parentZ),String(p.z),st.X.length,st.c]);
  if(p.mode||p.hcode)ex.push([idx,p.mode,p.hcode,p.literal]);
  for(let i=w.children.length-1;i>=0;--i)stack.push({st:w.children[i],parentZ:w.z});
}
if(total!==369516)throw Error("Different witness tree of size "+total);
const val=encode(function*(){yield {tr,ex};});
const packet={header:val.header,cut:base64(val.cut),sparse:base64(val.sparse)};
fs.writeFileSync(process.argv[2],JSON.stringify(packet)+"\n");
console.log(JSON.stringify({rows:total,nonterminals:tr.length,overrides:ex.length,cut_bytes:val.cut.length,sparse_bytes:val.sparse.length,packet_bytes:fs.statSync(process.argv[2]).size}));

"use strict";
function partition(reader,arithmetic,bound){
 const nodes=[];const allFactors=new Set();const root={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};let count=0,priced=0,edges=0;
 function record(t){const id=nodes.length;nodes.push(t);for(const v of t.xs)allFactors.add(v);return id;}
 function visit(st,prior,xs){
  const at=count++;const before=reader.position();const old=reader.step(st,prior);
  let children=[];
  if(!old.terminal){priced++;edges+=old.children.length;
   const expected=st.c?old.children.map(k=>[BigInt(k.b),BigInt(k.D),k.X.map(BigInt)]):arithmetic.successor(BigInt(st.b),BigInt(st.D),xs,BigInt(old.z));
   const by=new Map(expected.map(k=>[String(k[0]),k]));
   if(by.size!==old.children.length)throw Error("Wrong arity "+at);
   for(const ch of old.children){
    const actual=by.get(String(ch.b));
    if(!actual||String(actual[1])!==ch.D||actual[2].map(String).sort().join()!==ch.X.map(String).sort().join())throw Error("Wrong state "+at);
    children.push(visit(ch,old.z,actual[2]));
   }
  }else if(old.children.length||2n*3n**BigInt(st.c+1)*xs.reduce((a,b)=>a*b,1n)>BigInt(st.D))throw Error("Wrong terminal");
  let size=1+children.reduce((n,k)=>n+k.size,0);
  while(size>bound){let best=0;for(let j=1;j<children.length;j++)if(children[j].size>children[best].size)best=j;
   const cut=children[best];if(!cut.size)throw Error("Failed partition");size-=cut.size;const pos=record(cut);children[best]={size:0,deps:[pos]};
  }
  return {level:st.level,c:st.c,b:String(st.b),D:st.D,xs:xs.map(String),before,after:reader.position(),prior:String(prior),preorder:at,size,deps:children.flatMap(ch=>ch.deps)};
 }
 record(visit(root,0,root.X.map(BigInt)));
 if(count!==369516||edges!==369515||priced!==278368||nodes.reduce((n,c)=>n+c.size,0)!==count||Math.max(...nodes.map(n=>n.size))>bound)throw Error("Incomplete partition");
 return {count,edges,priced,bound,max:Math.max(...nodes.map(c=>c.size)),factors:[...allFactors].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1),cuts:nodes};
}
module.exports={partition};

"use strict";
const fs=require("node:fs"),{DegreeReader,pricesFor}=require("./47-degree-replay.cjs");
const lib=require("./high_horizon.cjs");
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
const ceil=(a,b)=>(a+b-1n)/b;
function encodeVar(bytes,value){
  let n=BigInt(value);
  do{const byte=Number(n&127n);n>>=7n;bytes.push(byte+(n?128:0));}while(n);
}
function natBytes(bytes){
  const words=[];
  for(let i=0;i<bytes.length;i+=512){
    const hex=Buffer.from(bytes.subarray(i,i+512)).reverse().toString("hex").replace(/^0+/,"")||"0";
    words.push("(.word 0x"+hex+")");
  }
  function tree(xs){
    if(xs.length===1)return xs[0];
    return "(.branch "+tree(xs.filter((_,i)=>i%2===0))+" "+tree(xs.filter((_,i)=>i%2===1))+")";
  }
  return tree(words);
}
function rewrite(old,overrides){
  let cursor=0,previous=-1;const bytes=[],offsets=new Map();
  function read(){
    let n=0n,shift=0n;
    do{if(cursor>=old.length)throw Error("Truncated sparse source");const b=old[cursor++];
      n+=BigInt(b&127)<<shift;if(b<128)return n;shift+=7n;}while(true);
  }
  while(cursor<old.length){
    const gap=read();encodeVar(bytes,gap);
    previous+=Number(gap)+1;offsets.set(previous,bytes.length);
    const op=read();encodeVar(bytes,op);
    if(op%4n!==3n)continue;
    const mask=read(),values=[];for(let bits=mask;bits;bits>>=1n)if(bits&1n)values.push(read());
    if(overrides.has(previous)){
      const [mode,length]=overrides.get(previous);
      encodeVar(bytes,(1n<<BigInt(length))+BigInt(mode-4));
    }else{encodeVar(bytes,mask);for(const price of values)encodeVar(bytes,price);}
  }
  return {sparse:Buffer.from(bytes),offsets};
}
if(require.main===module){
  const [v1Lean,v1Cursors,globalCursors,output]=process.argv.slice(2);
  const base=JSON.parse(fs.readFileSync(v1Cursors)),global=JSON.parse(fs.readFileSync(globalCursors));
  const reader=new DegreeReader(fs.readFileSync(v1Lean,"utf8"),base);
  const stack=[[start,null]],overrides=new Map(),modes={4:0,5:0};
  while(stack.length){
    const [st,parent]=stack.pop(),[,sparseIndex,idx,next]=reader.position();
    const literal=idx===next&&reader.sparse[sparseIndex]%4===3,w=reader.step(st,parent);
    if(literal&&!w.terminal){
      const H=BigInt(w.H),z=BigInt(w.z),sc=BigInt(w.scale),floor=ceil(2n*sc,H-1n),twice=2n*lib.K(st);
      const rows=lib.primeRows(st,H);
      for(const mode of [4,5]){
        const p=pricesFor(st,rows,z,H,sc,floor,mode);
        const covers=rows.every(t=>t.q<z||!t.j&&!t.indices.length||
          (t.indices.reduce((a,i)=>a+p[i+1],BigInt(t.j)*p[0]))*(t.q-1n)>=2n*sc);
        if(covers&&lib.budget(st,twice,sc,z,H,w.e,p)){
          modes[mode]++;overrides.set(idx,[mode,st.X.length+(st.c?1:0)]);break;
        }
      }
    }
    for(let j=w.children.length-1;j>=0;j--)stack.push([w.children[j],w.z]);
  }
  const {sparse,offsets}=rewrite(reader.sparse,overrides);
  function exact(bit,old){return [bit,old.next===-1?sparse.length:offsets.get(old.next),old.index,old.next];}
  const starts=global.chunks.map((c,id)=>{
    if(base.cut_start_end[id][0]!==id)throw Error("Cut order mismatch");
    return [id,exact(base.cut_start_end[id][1],c.begin),exact(base.cut_start_end[id][2],c.end)];
  });
  const meta={format:"W114-degree-v2",cut_bytes:reader.cut.length,cut_bits:base.cut_bits,sparse_bytes:sparse.length,
    counts:base.counts,symbols:base.symbols,price_modes:modes,nonterminals:reader.index,root:global.root,
    columns:["bit","byte","index","next"],cut_start_end:starts};
  const lean="import MathFleet.W114.Stream47\n\nnamespace MathFleet.W114.Branch47Data\nopen MathFleet.W114.Stream47\n\n"+
    "def packet : Packet :=\n  ⟨"+natBytes(reader.cut)+",\n   "+natBytes(sparse)+","+sparse.length+",⟨["+
    base.counts+"],#["+base.symbols+"]⟩⟩\n\nend MathFleet.W114.Branch47Data\n";
  fs.writeFileSync(output+".lean",lean);fs.writeFileSync(output+"-cursors.json",JSON.stringify(meta)+"\n");
  console.log(JSON.stringify({overrides:modes,raw_bytes:reader.cut.length+sparse.length,lean_bytes:Buffer.byteLength(lean)}));
}

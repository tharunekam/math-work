"use strict";
const fs=require("node:fs"), crypto=require("node:crypto");
const lib=require("./high_horizon.cjs"), {check}=require("./high47.cjs");
const excluded=new Set([23n,137n,547n]);
const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]};
const ceil=(a,b)=>(a+b-1n)/b, asNat=x=>x<=BigInt(Number.MAX_SAFE_INTEGER)?Number(x):x.toString();

function numericWords(text){
  const tokens=text.match(/\(\.word|\(\.branch|0x[\da-f]+|\)/g);
  let i=0;
  function tree(){
    const kind=tokens[i++];let result;
    if(kind==="(.word"){
      const hex=tokens[i++].slice(2).padStart(1024,"0");
      if(hex.length!==1024)throw Error("Word exceeds 512 bytes");
      result=[Buffer.from(hex,"hex").reverse()];
    }else if(kind==="(.branch"){
      const evens=tree(),odds=tree();result=[];
      if(evens.length<odds.length||evens.length>odds.length+1)throw Error("Uneven packet tree");
      for(let k=0;k<evens.length;k++){result.push(evens[k]);if(k<odds.length)result.push(odds[k]);}
    }else throw Error("Expected numeric packet tree");
    if(tokens[i++]!==")")throw Error("Unterminated numeric packet tree");
    return result;
  }
  const cut=Buffer.concat(tree()),sparse=Buffer.concat(tree());
  if(i!==tokens.length)throw Error("Trailing numeric packet tokens");
  return {cut,sparse};
}
function varint(get){
  let n=0n,shift=0n;
  for(;;){const b=get();if(b===undefined)throw Error("Truncated ULEB128");
    n+=BigInt(b&127)<<shift;if(b<128)return n;shift+=7n;}
}
function pricesFor(st,rows,z,H,scale,floor,mode){
  const p=Array(st.X.length+1).fill(floor),seen=new Set();
  for(const t of rows){
    if(t.q<z||t.q>H||!t.j&&!t.indices.length)continue;
    const key=t.j+":"+t.indices.join(",");
    if(seen.has(key))continue;seen.add(key);
    const ix=t.indices.map(i=>i+1);
    const want=ceil(2n*scale,t.q-1n),paid=ix.reduce((a,i)=>a+p[i],BigInt(t.j)*p[0]);
    if(paid>=want)continue;
    if(mode===0){
      const unit=ceil(want,BigInt(t.j+ix.length));
      if(t.j&&p[0]<unit)p[0]=unit;for(const i of ix)if(p[i]<unit)p[i]=unit;
    }else if(mode===4){
      const d=ceil(want-paid,BigInt(t.j+ix.length));
      if(t.j)p[0]+=d;for(const i of ix)p[i]+=d;
    }else{
      const i=mode===5&&t.j?0:ix.length?(mode===2?ix[0]:ix[ix.length-1]):0;
      p[i]+=ceil(want-paid,BigInt(i===0?t.j:1));
    }
  }
  return p;
}
class DegreeReader{
  constructor(src,meta){
    const a=numericWords(src);
    if(!src.replace(/\s/g,"").includes(",⟨["+meta.counts+"],#["+meta.symbols+"]⟩"))throw Error("Codebook differs");
    this.cut=a.cut.subarray(0,meta.cut_bytes);this.sparse=a.sparse.subarray(0,meta.sparse_bytes);
    if(a.cut.length-meta.cut_bytes>=512||a.sparse.length-meta.sparse_bytes>=512)throw Error("Bad byte bounds");
    this.meta=meta;this.bit=0;this.byte=0;this.index=0;this.next=-1;this.advance();
  }
  advance(){this.next=this.byte===this.sparse.length?-1:this.next+1+Number(this.var());}
  var(){return varint(()=>this.sparse[this.byte++]);}
  position(){return [this.bit,this.byte,this.index,this.next];}
  symbol(){
    let c=0,first=0,start=0;
    for(const count of this.meta.counts){
      if(this.bit>=this.meta.cut_bits)throw Error("Cut stream truncated");
      c=2*c+((this.cut[this.bit>>3]>>(7-(this.bit++&7)))&1);
      if(c>=first&&c<first+count)return this.meta.symbols[start+c-first];
      first=2*(first+count);start+=count;
    }
    throw Error("Invalid Huffman code");
  }
  step(st,parent){
    const twice=2n*lib.K(st),D=BigInt(st.D);
    if(D>=twice)return {terminal:true,children:[]};
    const gap=twice-D,b=BigInt(st.b),id=this.index++;
    let mode=0,hcode=0,literal=null;
    if(this.next===id){
      const op=Number(this.var());mode=op%4;hcode=Math.floor(op/4);
      if(mode===3){
        const mask=this.var(),n=st.X.length+(st.c?1:0),lim=1n<<BigInt(n);
        if(mask>=lim){
          mode=4+Number(mask-lim);if(mode!==4&&mode!==5)throw Error("Unknown price override");
        }else{
          literal=[];for(let i=0;i<n;i++)literal.push(mask&(1n<<BigInt(i))?this.var():0n);
        }
      }
      this.advance();
    }
    const H=[1024n,4n*(b+1n),ceil(128n*BigInt(st.X.length+st.c+1)*twice,gap)].reduce((a,x)=>a>x?a:x)*[1n,16n,256n][hcode];
    const scale=1n<<BigInt(Math.max(24,ceil(twice,gap).toString(2).length+23));
    const rows=lib.primeRows(st,H),eligible=rows.filter(t=>t.q>b&&!excluded.has(t.q)),tag=this.symbol();
    let z;
    if(tag===0)z=b+1n;
    else if(tag===1)z=H;
    else if(tag===2){if(parent===null)throw Error("Parent cutoff absent");z=BigInt(parent);}
    else{const t=eligible[tag-3];if(!t)throw Error("Degree beyond eligible list");z=t.q+1n;}
    const e=[2,3,5,7,13,17,19,31,61,89,107,127,521].find(k=>(1n<<BigInt(k))-1n>=z);
    const floor=ceil(2n*scale,H-1n),p=literal?(st.c?[]:[floor]).concat(literal.map(d=>d+floor)):pricesFor(st,rows,z,H,scale,floor,mode);
    const children=eligible.filter(t=>t.q<z).map(t=>({
      level:st.level-1,b:asNat(t.q),c:st.c-t.j,D:(D<<BigInt(t.k)).toString(),
      X:[...st.X.filter((_,i)=>!t.indices.includes(i)),asNat(t.q)].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)
    }));
    return {z:asNat(z),H:asNat(H),e,scale:asNat(scale),rate:asNat(p[0]),costs:p.slice(1).map(asNat),children};
  }
}
if(require.main===module){
  const [packetFile,cursorFile,globalFile]=process.argv.slice(2),src=fs.readFileSync(packetFile,"utf8");
  const meta=JSON.parse(fs.readFileSync(cursorFile)),global=JSON.parse(fs.readFileSync(globalFile));
  const reader=new DegreeReader(src,meta),digest=crypto.createHash("sha256"),shape=crypto.createHash("sha256");
  const before=new Map(),after=new Map();
  for(const [id,b,e] of meta.cut_start_end){
    const chunk=global.chunks[id];
    if(!Array.isArray(b))continue;   // V1 stores only the two cutoff bit positions.
    before.set(chunk.preorder,b);
    const k=chunk.preorder+chunk.subtree_rows,existing=after.get(k);
    if(existing&&String(existing)!==String(e))throw Error("Overlapping endpoint disagrees");
    after.set(k,e);
  }
  let count=0,terminals=0;
  const stack=[[start,null]];
  function cursor(table){if(table.has(count)&&String(table.get(count))!==String(reader.position()))throw Error("Cursor mismatch at "+count);}
  while(stack.length){
    cursor(before);cursor(after);
    const [st,parent]=stack.pop(),w=reader.step(st,parent);
    if(!check(st,w))throw Error("Invalid witness at "+JSON.stringify(st));
    digest.update(JSON.stringify({state:st,witness:w})+"\n");
    shape.update(JSON.stringify([st,w.z,w.H,w.scale,w.e,w.children])+"\n");
    count++;if(w.terminal)terminals++;
    for(let i=w.children.length-1;i>=0;i--)stack.push([w.children[i],w.z]);
  }
  cursor(after);
  if(count!==369516||reader.index!==278368||reader.bit!==meta.cut_bits||reader.byte!==meta.sparse_bytes||reader.next!==-1)throw Error("Incomplete replay");
  console.log(JSON.stringify({format:meta.format,accepted:count,terminals,nonterminals:reader.index,cut_bits:reader.bit,
    sparse_bytes:reader.byte,cuts:global.chunks.length,shape_sha256:shape.digest("hex"),witness_sha256:digest.digest("hex")}));
}
module.exports={DegreeReader,numericWords,pricesFor};

"use strict";
const lib=require("./high_horizon.cjs");
const {greedy,scratchRows}=require("./compact47.cjs");
const {check}=require("./high47.cjs");
const incl=q=>q!==23n&&q!==137n&&q!==547n;
const asJSON=x=>x<=BigInt(Number.MAX_SAFE_INTEGER)?Number(x):x.toString();
const ceil=(a,b)=>(a+b-1n)/b;
function unbase64(s){
  const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];
  for(let i=0;i<s.length;i+=4){
    const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|
      ((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));
    a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);
  }
  return a;
}
function readVar(byte){
  let x=0n,p=0n;
  for(;;){const b=byte();if(b===undefined)throw Error("Truncated ULEB128");x+=BigInt(b&127)<<p;
    if(b<128)return x;p+=7n;}
}
class Reader {
  constructor(packet,position,primeRows=lib.primeRows) {
    this.primeRows=primeRows;
    this.meta=packet.header;this.cut=unbase64(packet.cut);this.sparse=unbase64(packet.sparse);
    this.books=this.meta.books;
    if(position){this.bit=position.bit;this.byte=position.byte;this.index=position.index;this.next=position.next;}
    else {this.bit=0;this.byte=0;this.index=0;this.next=-1;this.advance();}
  }
  position(){return {bit:this.bit,byte:this.byte,index:this.index,next:this.next};}
  advance(){
    if(this.byte===this.sparse.length){this.next=-1;return;}
    const before=this.next;
    this.next=before+1+Number(readVar(()=>this.sparse[this.byte++]));
  }
  bits(n){
    let a=0;
    for(let i=0;i<n;++i){if(this.bit>=this.meta.bit_length)throw Error("Truncated cutoff stream");
      a=2*a+((this.cut[this.bit>>3]>>(7-(this.bit&7)))&1);this.bit++;}
    return a;
  }
  symbol(id){
    const book=this.books[id];let c=0,first=0,start=0;
    for(const count of book.counts){
      c=2*c+this.bits(1);
      if(c-first>=0&&c-first<count)return book.symbols[start+c-first];
      first=2*(first+count);start+=count;
    }
    throw Error("Invalid Huffman symbol");
  }
  step(st,parentZ) {
    const twice=2n*lib.K(st),D=BigInt(st.D);
    if(st.level<=0)throw Error("Zero-level witness");
    if(D>=twice)return {terminal:true,children:[]};
    const gap=twice-D,id=this.index++;
    let mode=0,hcode=0,literal=null;
    if(this.next===id){
      const op=Number(readVar(()=>this.sparse[this.byte++]));
      mode=op%4;hcode=Math.floor(op/4);
      if(mode===3){
        const mask=readVar(()=>this.sparse[this.byte++]);literal=[];
        const n=st.X.length+(st.c?1:0);
        for(let i=0;i<n;++i)literal.push(mask&(1n<<BigInt(i))?readVar(()=>this.sparse[this.byte++]):0n);
        if(mask>>BigInt(n))throw Error("Invalid literal mask");
      }
      this.advance();
    }
    const h0=[1024n,4n*(BigInt(st.b)+1n),ceil(128n*BigInt(st.X.length+st.c+1)*twice,gap)].reduce((a,b)=>a>b?a:b);
    const H=h0*[1n,16n,256n][hcode],scale=1n<<BigInt(Math.max(24,ceil(twice,gap).toString(2).length+23));
    let z;const tag=this.symbol(0);
    if(tag===0)z=BigInt(st.b)+1n;
    else if(tag===1)z=H;
    else if(tag===2){if(parentZ===null)throw Error("Missing parent cutoff");z=BigInt(parentZ);}
    else if(tag===3){
      const mask=BigInt(this.symbol(1)),u=this.symbol(2),offset=u%2?-(u+1)/2:u/2;
      const j=st.c?this.bits(st.c.toString(2).length):0;
      if(j>st.c||mask>>BigInt(st.X.length))throw Error("Invalid factor code");
      let factor=3n**BigInt(j);for(let i=0;i<st.X.length;++i)if(mask&(1n<<BigInt(i)))factor*=BigInt(st.X[i]);
      const k=Math.max(1,ceil(twice,gap*factor).toString(2).length)+offset;
      if(k<1)throw Error("Invalid binary exponent");z=factor<<BigInt(k);
    }else if(tag===4)z=readVar(()=>this.bits(8));else throw Error("Unknown cutoff type");
    const e=[2,3,5,7,13,17,19,31,61,89,107,127,521].find(k=>(1n<<BigInt(k))-1n>=z);
    const floor=ceil(2n*scale,H-1n),rows=this.primeRows(st,H);
    const prices=literal?(st.c?[]:[floor]).concat(literal.map(x=>x+floor)):
      greedy(mode+1,st.X.length+1,floor,scratchRows(rows,z,H,scale));
    const children=rows.filter(t=>t.q>BigInt(st.b)&&t.q<z&&incl(t.q)).map(t=>({
      level:st.level-1,b:asJSON(t.q),c:st.c-t.j,D:(D<<BigInt(t.k)).toString(),
      X:[...st.X.filter((_,i)=>!t.indices.includes(i)),asJSON(t.q)].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)
    }));
    return {z:asJSON(z),H:asJSON(H),e,scale:asJSON(scale),rate:asJSON(prices[0]),costs:prices.slice(1).map(asJSON),children};
  }
}
module.exports={Reader,unbase64};
if(require.main===module){
  const fs=require("node:fs"),crypto=require("node:crypto");
  const packet=JSON.parse(fs.readFileSync(process.argv[2],"utf8")),reader=new Reader(packet);
  const start={level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},stack=[{state:start,parentZ:null}];
  const digest=crypto.createHash("sha256");let count=0,minimum=45,term=0;
  while(stack.length){
    const {state,parentZ}=stack.pop(),witness=reader.step(state,parentZ);
    if(!check(state,witness))throw Error("Invalid witness at "+JSON.stringify(state));
    digest.update(JSON.stringify({state,witness})+"\n");count++;minimum=Math.min(minimum,state.level);
    if(witness.terminal)term++;
    for(let i=witness.children.length-1;i>=0;--i)stack.push({state:witness.children[i],parentZ:witness.z});
  }
  const pos=reader.position();
  if(pos.bit!==packet.header.bit_length||pos.byte!==reader.sparse.length||pos.next!==-1||
     pos.index!==packet.header.nonterminals||count!==369516)throw Error("Incomplete policy traversal");
  console.log(JSON.stringify({accepted_rows:count,terminal_rows:term,minimum_level:minimum,
    nonterminals:pos.index,cutoff_bits:pos.bit,sparse_bytes:pos.byte,reconstructed_sha256:digest.digest("hex")}));
}

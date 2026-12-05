"use strict";

function book(frequencies) {
  const leaves=[...frequencies.entries()].map(([symbol,weight])=>({symbol,weight,first:symbol}));
  const nodes=leaves.slice();
  while(nodes.length>1) {
    nodes.sort((a,b)=>a.weight-b.weight||a.first-b.first);
    const a=nodes.shift(),b=nodes.shift();
    nodes.push({a,b,weight:a.weight+b.weight,first:Math.min(a.first,b.first)});
  }
  const ordered=[];
  function visit(x,n) {
    if(x.symbol!==undefined)ordered.push([Math.max(1,n),x.symbol]);
    else {visit(x.a,n+1);visit(x.b,n+1);}
  }
  visit(nodes[0],0);
  ordered.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);
  const counts=Array(ordered[ordered.length-1][0]).fill(0),symbols=[],codes=new Map();
  let value=0n,prev=0;
  for(const [n,s] of ordered){
    value<<=BigInt(n-prev);codes.set(s,[value,n]);counts[n-1]++;symbols.push(s);++value;prev=n;
  }
  return {counts,symbols,codes};
}
function varint(dst,x) {
  let n=BigInt(x);
  do {const byte=Number(n&127n);n>>=7n;dst.push(byte+(n?128:0));}while(n);
}
function zig(n) {return n>=0?2*n:-2*n-1;}
class Bits {
  constructor(){this.bytes=[];this.current=0;this.used=0;this.total=0;}
  put(n,k){
    const v=BigInt(n);
    for(let i=k-1;i>=0;--i){
      this.current=2*this.current+Number((v>>BigInt(i))&1n);
      if(++this.used===8){this.bytes.push(this.current);this.current=0;this.used=0;}
    }
    this.total+=k;
  }
  finish(){if(this.used)this.bytes.push(this.current<<(8-this.used));return this.bytes;}
}
function encode(blocks) {
  const f=[new Map(),new Map(),new Map()];
  function inc(map,x){map.set(x,(map.get(x)??0)+1);}
  for(const {tr} of blocks())for(const [, , a] of tr){
    inc(f[0],a[0]);if(a[0]===3){inc(f[1],a[1]);inc(f[2],zig(a[2]));}
  }
  const books=f.map(book),bit=new Bits(),sparse=[];
  let previous=-1,states=0,overrides=0;
  const put=(i,x)=>{const [code,len]=books[i].codes.get(x);bit.put(code,len);};
  for(const {tr,ex} of blocks()){
    for(const [d,r,a,z,n,c] of tr){
      put(0,a[0]);
      if(a[0]===3){
        put(1,a[1]);put(2,zig(a[2]));
        if(c>0)bit.put(a[3],c.toString(2).length);
      } else if(a[0]===4){const vals=[];varint(vals,a[1]);for(const v of vals)bit.put(v,8);}
      ++states;
    }
    for(const [i,mode,hcode,literal] of ex){
      varint(sparse,i-previous-1);previous=i;varint(sparse,mode+4*hcode);++overrides;
      if(mode===3){
        let mask=0n;
        literal.forEach((v,j)=>{if(BigInt(v))mask|=1n<<BigInt(j);});varint(sparse,mask);
        literal.forEach(v=>{if(BigInt(v))varint(sparse,v);});
      }
    }
  }
  return {header:{format:"W114-W47-POLICY-1",nonterminals:states,overrides,
      bit_length:bit.total,books:books.map(({counts,symbols})=>({counts,symbols}))},
    cut:bit.finish(),sparse};
}
function base64(a) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  let out="";
  for(let i=0;i<a.length;i+=3){
    const v=(a[i]<<16)|((a[i+1]||0)<<8)|(a[i+2]||0);
    out+=alphabet[(v>>>18)&63]+alphabet[(v>>>12)&63]+(i+1<a.length?alphabet[(v>>>6)&63]:"=")+(i+2<a.length?alphabet[v&63]:"=");
  }
  return out;
}
module.exports={encode,base64};

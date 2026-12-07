// Run with node verify_translated_window_codec.js.
"use strict";
function layout() {
  const segments=[];let oldData=0,oldTag=0,pos=0;
  for(let l=0;l<=3;l++){
    const data=2**(l*l),tag=Math.ceil(3*(l+1)**2+20*Math.log2(l+2))+8;
    for(const [axis,begin,end] of [["x",oldData,data],["t",oldTag,tag]]){
      const w=end-begin;
      segments.push({axis,begin,w,pos});pos+=w+2;
    }
    oldData=data;oldTag=tag;
  }
  return segments;
}
const chunks=layout();
function encode(x,t){let e=0n;for(const c of chunks){const a=c.axis==="x"?x:t;
 e|=((a>>BigInt(c.begin))&((1n<<BigInt(c.w))-1n))<<BigInt(c.pos);}return e;}
function decode(e){const out={x:0n,t:0n};for(const c of chunks)out[c.axis]+=((e>>BigInt(c.pos))&((1n<<BigInt(c.w+2))-1n))<<BigInt(c.begin);return out;}
let count=0;
const pairs=[[0n,0n],[1n,1n],[255n,2n],[256n,127n],[257n,128n],[65535n,255n],[65536n,256n],[(1n<<99n)-1n,1n<<45n],[1n<<120n,(1n<<53n)-1n]];
for(const a of pairs)for(const b of pairs)for(const c of pairs){
 const got=decode(encode(...a)+encode(...b)+encode(...c));
 if(got.x!==a[0]+b[0]+c[0]||got.t!==a[1]+b[1]+c[1])throw Error("carry transport");
 count++;
}
const old=[0,4,7,27,32,93,137,212,355,500,667,864],stages=[[0,4,7],[27,32,93,137],[212,355,500,667,864]],tags=[0,1,4];
const coded=stages.flatMap((xs,j)=>xs.map(x=>encode(BigInt(x-xs[0]),BigInt(tags[j]))));
const triples=new Set();
for(let i=0;i<coded.length;i++)for(let j=i;j<coded.length;j++)for(let k=j;k<coded.length;k++){
 const v=coded[i]+coded[j]+coded[k];if(triples.has(v))throw Error("tagged compression collision");triples.add(v);
}
console.log(JSON.stringify({tested_coordinate_triples:count,source_sites:old.length,encoded_triple_sums:triples.size}));

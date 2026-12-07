'use strict';
function halfRows(width,count){
  const rows=[],ends=Array.from({length:width},(_,i)=>{
    const triples=[];for(let d=1;3*d<=i;d++)triples.push((1<<(i-d))|(1<<(i-2*d))|(1<<(i-3*d)));return triples;
  });
  function visit(i,mask,left){
    if(!left){rows.push(mask);return;}if(width-i<left)return;
    visit(i+1,mask,left);
    if(ends[i].every(t=>(mask&t)!==t))visit(i+1,mask|(1<<i),left-1);
  }
  visit(0,0,count);return rows;
}
function columns(rows,width){
  return Array.from({length:width},(_,k)=>{
    const plane=new Uint32Array(Math.ceil(rows.length/32));
    for(let j=0;j<rows.length;j++)if((rows[j]>>k)&1)plane[j>>>5]|=1<<(j&31);
    let hex='';for(let i=plane.length-1;i>=0;i--)hex+=plane[i].toString(16).padStart(8,'0');
    return BigInt('0x'+(hex||'0'));
  });
}
// Every descendant selects the bits in the intersection stored at its parent.
// Apply a cross-parity restriction at its first common ancestor only.
function fixedTrie(rows){
  function build(lo,hi,from){
    if(hi-lo===1)return {word:rows[lo]};
    let pos=from;while(((rows[lo]^rows[hi-1])&(1<<pos))===0)pos++;
    let left=lo,right=hi;while(left<right){const m=(left+right)>>>1;if(rows[m]&(1<<pos))right=m;else left=m+1;}
    const a=build(lo,left,pos+1),b=build(left,hi,pos+1);return {word:a.word&b.word,a,b};
  }
  return build(0,rows.length,0);
}
const spread12=Array.from({length:4096},(_,x)=>{let y=0;for(let i=0;i<12;i++)if(x&(1<<i))y+=2**(2*i);return y;});
function spread(x){return spread12[x&4095]+2**24*spread12[x>>>12];}
function prepareMode(even,odd,required){
  const parities=[halfRows(23,even),halfRows(22,odd)];
  if(required===true){parities[0]=parities[0].filter(w=>(w&3)===3);parities[1]=parities[1].filter(w=>(w&1)!==0);}
  else if(typeof required==='number'){
    const evenBits=(required&1)|((required>>>1)&2)|((required>>>2)&4),oddBits=((required>>>1)&1)|((required>>>2)&2);
    parities[0]=parities[0].filter(w=>(w&7)===evenBits);
    parities[1]=parities[1].filter(w=>(w&3)===oddBits);
  }
  const f=Number(parities[0].length>parities[1].length);
  const fixed=parities[f],other=parities[1-f];
  const planes=columns(other,22+f),guards=new Map();
  for(let d=1;3*d<45;d+=2)for(let a=0;a+3*d<45;a++){
    const on=[],off=[];for(let j=0;j<4;j++){const x=a+d*j;(x%2===f?on:off).push(x>>>1);}
    const key=(1<<on[0])|(1<<on[1]);
    guards.set(key,(guards.get(key)||0n)|(planes[off[0]]&planes[off[1]]));
  }
  const digits=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
  function weight(z){let n=0;for(const c of z.toString(16))n+=digits[parseInt(c,16)];return n;}
  const order=[...guards].map(([key,excluded])=>({key,excluded,weight:weight(excluded)})).sort((a,b)=>b.weight-a.weight||a.key-b.key);
  return function enumeratePart(part,parts,emit){
  if(!Number.isInteger(part)||!Number.isInteger(parts)||part<0||part>=parts)throw Error('invalid partition');
  const first=Math.floor(part*fixed.length/parts),stop=Math.floor((part+1)*fixed.length/parts),rows=fixed.slice(first,stop);
  let nodes=0,intersections=0,hits=0;
  function visit(t,last,survivors){
    nodes++;
    for(const {key,excluded} of order)if((t.word&key)===key&&(last&key)!==key){
      survivors&=~excluded;intersections++;if(!survivors)return;
    }
    if(t.a){visit(t.a,t.word,survivors);visit(t.b,t.word,survivors);return;}
    const hex=survivors.toString(16),fw=spread(t.word);
    for(let end=hex.length,offset=0;end>0;end-=8,offset+=32){
      let bits=parseInt(hex.slice(Math.max(0,end-8),end),16)>>>0;
      while(bits){const j=offset+31-Math.clz32(bits&-bits);bits=(bits&(bits-1))>>>0;
        const ow=spread(other[j]);emit(f===0?fw+2*ow:ow+2*fw);hits++;}
    }
  }
  if(rows.length)visit(fixedTrie(rows),0,(1n<<BigInt(other.length))-1n);
  return {even,odd,part,parts,first,stop,fixedParity:f,allFixedRows:fixed.length,columns:other.length,nodes,intersections,hits};
}
}
let lastEven=-1,lastOdd=-1,lastRequired=false,current;
function enumerateMode(even,odd,part,parts,emit,required=false){
  if(even!==lastEven||odd!==lastOdd||required!==lastRequired){current=prepareMode(even,odd,required);lastEven=even;lastOdd=odd;lastRequired=required;}
  return current(part,parts,emit);
}
module.exports={enumerateMode,halfRows,columns,fixedTrie};

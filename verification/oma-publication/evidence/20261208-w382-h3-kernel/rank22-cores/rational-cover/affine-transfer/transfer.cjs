"use strict";
const WIDTH=9, BLOCK=2**WIDTH, BLOCKS=45/WIDTH;
function blocks(word) { const v=[];for(let j=0;j<BLOCKS;j++){v.push(word%BLOCK);word=Math.floor(word/BLOCK);}return v; }
function table(values) {
  const out=new Uint32Array(BLOCKS*BLOCK);
  for(let j=0;j<BLOCKS;j++) for(let mask=1;mask<BLOCK;mask++){
    const bit=mask&-mask;
    out[j*BLOCK+mask]=out[j*BLOCK+mask-bit]+values[j*WIDTH+31-Math.clz32(bit)];
  }
  return out;
}
function evaluate(row, slices) {
  return row[slices[0]]+row[512+slices[1]]+row[1024+slices[2]]+row[1536+slices[3]]+row[2048+slices[4]];
}
function affineTemplates(archive, capacities) {
  const seen=new Set(),templates=[];
  function visit(word,node,trace){
    if(node[0]===1){visit(word,node[2],trace+'0');visit(word,node[3],trace+'1');return;}
    if(node[0]!==0)throw Error("unexpected leaf kind");
    const rows=node[2].filter(row=>row[0]===1).slice().sort((a,b)=>a[1]-b[1]||a[2]-b[2]||a[3]-b[3]||a[4]-b[4]);
    const key=JSON.stringify(rows);if(seen.has(key))return;seen.add(key);
    const coeff=Array(90).fill(0);let budget=0;
    for(const [,start,step,n,w] of rows) {
      if(w<=0||start<0||step<1||n<1||n>29||start+(n-1)*step>=90)throw Error("invalid original affine interval");
      budget+=w*capacities[n];
      for(let j=0;j<n;j++)coeff[start+j*step]+=w;
    }
    const credit=table(coeff.slice(0,45));
    const deficit=table(coeff.slice(45).map(x=>Math.max(0,1000-x)));
    templates.push({word,trace,budget,credit,deficit,rows});
  }
  for(const [word,node] of archive)visit(word,node,'');
  return templates;
}
function availableRight() {
 const masks=[];
 for(let j=0;j<45;j++){
   const end=45+j,group=[];
   for(let step=j+1;3*step<=end;step++){
     let lo=0,hi=0;
     for(let t=1;t<=3;t++){
       const x=end-t*step;
       if(x<32)lo|=1<<x;else hi|=1<<(x-32);
     }
     group.push([lo,hi]);
   }
   masks.push(group);
 }
 return word=>{
    const lo=word|0,hi=Math.floor(word/2**32);let bits=0;
    for(let j=0;j<45;j++)if(!masks[j].some(([a,b])=>(lo&a)===a&&(hi&b)===b))bits+=2**j;
    return bits;
 };
}
function prove(t,left,live,goal) {
  return t.budget-evaluate(t.credit,left)+evaluate(t.deficit,live)<1000*(goal+1);
}
module.exports={affineTemplates,availableRight,blocks,evaluate,prove};
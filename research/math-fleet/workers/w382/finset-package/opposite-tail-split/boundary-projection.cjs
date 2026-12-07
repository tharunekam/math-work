'use strict';
const {halfRows,columns,fixedTrie}=require('./enumerate.cjs');
function boundaryProjection(target,protectedBits=[0,3,7,12]){
  if(protectedBits.length!==4||new Set(protectedBits).size!==4||protectedBits.some(x=>x<0||x>=23))throw Error('invalid four boundary bits');
  const table=new Uint16Array(1<<22),over=Array.from({length:16},(_,p)=>{let out=0;for(let q=0;q<16;q++)if((q&p)===p)out|=1<<q;return out;});
  const project=new Uint8Array(1<<23);
  for(let i=0;i<4;i++){const b=1<<protectedBits[i];for(let j=0;j<project.length;j+=2*b)for(let k=j+b;k<j+2*b;k++)project[k]|=1<<i;}
  let nodes=0,leaves=0,fullBridges=0;const counts=[];
  for(let k=Math.max(0,target-14);k<=13;k++){
    const near=halfRows(22,k),far=halfRows(23,target-k),planes=columns(far,23);
    if(!near.length||!far.length)continue;
    const words=Array.from({length:16},()=>new Uint32Array(Math.ceil(far.length/32)));
    for(let j=0;j<far.length;j++)words[project[far[j]]][j>>>5]|=1<<(j&31);
    const groups=words.map(cols=>{let hex='';for(let j=cols.length-1;j>=0;j--)hex+=cols[j].toString(16).padStart(8,'0');return BigInt('0x'+(hex||'0'));});
    const full=(1n<<BigInt(far.length))-1n,guard=new Map();
    for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
      let n=0,f=0;for(let j=0;j<4;j++){const z=a+j*d;if(z<22)n|=1<<z;else f|=1<<(z-22);}
      if(!n||!f)continue;let bad=full;
      for(let v=f;v;v&=v-1)bad&=planes[31-Math.clz32(v&-v)];
      guard.set(n,(guard.get(n)||0n)|bad);
    }
    const hexWeight=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4];
    const weight=x=>{let n=0;for(const c of x.toString(16))n+=hexWeight[parseInt(c,16)];return n;};
    const order=[...guard].map(([required,bad])=>({required,bad,priority:weight(bad)})).sort((x,y)=>y.priority-x.priority||x.required-y.required);
    let accepted=0;
    function visit(t,prior,survivors){
      nodes++;
      for(const {required,bad} of order)if((t.word&required)===required&&(prior&required)!==required){
        survivors&=~bad;if(!survivors)return;
      }
      if(t.a){visit(t.a,t.word,survivors);visit(t.b,t.word,survivors);return;}
      let possible=0;
      for(let p=0;p<16;p++)if((possible&(1<<p))===0&&(survivors&groups[p])!==0n)possible|=over[p];
      if(!possible)throw Error('unclassified far survivor');
      table[t.word]=possible;accepted++;leaves++;
      if(possible===65535)fullBridges++;
    }
    visit(fixedTrie(near),0,full);counts.push([k,near.length,far.length,accepted]);
  }
  const cuts=[0,6,12,18,22],layers=new Map([[22,table.slice()]]);
  for(let j=21;j>=0;j--){
    const bit=1<<j;
    for(let k=0;k<table.length;k+=2*bit)for(let z=k;z<k+bit;z++)table[z+bit]|=table[z];
    if(cuts.includes(j))layers.set(j,j===0?table:table.slice());
  }
  const byDepth=Array.from({length:23},(_,depth)=>layers.get(cuts.filter(k=>k<=depth).at(-1)));
  let possible=0,all=0;for(const x of table){if(x)possible++;if(x===65535)all++;}
  return {table,byDepth,project,report:{target,protectedBits,nodes,leaves,fullBridges,possible,all,counts}};
}
const reverse11=Uint16Array.from({length:2048},(_,x)=>{let y=0;for(let i=0;i<11;i++)y=(y<<1)|((x>>i)&1);return y;});
function rev22(x){return reverse11[x&2047]*2048+reverse11[x>>>11];}
function makePruner(projection,balanced=false){
  return (word,goal,capacity)=>{
    if(balanced && !(word%16))return false;
    const leftNearOrder=Math.floor(word/8388608),low=word%16,minSite=low?31-Math.clz32(low&-low):0;
    const farEnds=0x7fffff^((1<<(19+minSite))-1);
    return (near,future,far,used)=>{
      if(balanced && (rev22(near|future)<leftNearOrder || !(far&farEnds)))return true;
      const depth=future?31-Math.clz32(future&-future):22;
      if(!(projection.byDepth[depth][near|future]&(1<<projection.project[far])))return true;
      return Math.min(used+capacity[future],capacity[near|future])+capacity[far]<goal;
    };
  };
}
module.exports={boundaryProjection,makePruner};


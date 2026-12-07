import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
function maskedTwenty() {
  const table=new Uint8Array(1<<20);
  const populations=new Uint8Array(1<<20);
  for(let m=1;m<table.length;m++){
    populations[m]=populations[m>>1]+(m&1);
    let start=0,step=0;
    for(let d=1;3*d<20;d++){
      const ends=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
      if(ends){start=ends&-ends;step=d;break;}
    }
    if(!start){table[m]=populations[m];continue;}
    table[m]=Math.max(...[0,1,2,3].map(i=>table[m^(start<<(i*step))]));
  }
  return table;
}
function prepareRight(table) {
  const flags=Array.from({length:46},(_,j)=>1n<<BigInt(j));
  const low=flags.map(x=>x-1n), masks=[];
  const fixed=[], same=Array.from({length:45},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    if(sites[3]<45)continue;
    const left=sites.filter(i=>i<45).reduce((m,i)=>m|flags[i],0n);
    const right=sites.filter(i=>i>=45).map(i=>i-45);
    const last=right.at(-1),pivot=right.at(-2),earlier=right.slice(0,-2).reduce((m,i)=>m|flags[i],0n);
    const row={left,pivot,earlier,drop:flags[last]};
    if(!left)same[pivot].push(row);
    else fixed.push(row);
  }
  function score(n,available) {
    if(n<=20)return table[Number(available)];
    let a=table[Number(available&low[20])], b=table[Number(available>>BigInt(n-20))];
    if(n<=40)return Math.min(a+table[Number(available>>20n)],b+table[Number(available&low[n-20])]);
    a+=table[Number((available>>20n)&low[20])]+table[Number(available>>40n)];
    b+=table[Number(available&low[n-40])]+table[Number((available>>BigInt(n-40))&low[20])];
    return Math.min(a,b);
  }
  return function verify(leftWord,minimum=20,requiredTwelve=null) {
    let blocked=0n;
    const active=same.map(rows=>rows.slice());
    for(const row of fixed)if((leftWord&row.left)===row.left){
      if(row.pivot===undefined)blocked|=row.drop;
      else active[row.pivot].push(row);
    }
    let nodes=0;
    const words=[];
    function search(j,on,ban,count) {
      nodes++;
      const n=45-j;
      if(count+score(n,(ban>>BigInt(j))^low[n])<minimum)return;
      if(n===0){words.push([String(on),count]);return;}
      search(j+1,on,ban,count);
      if(!(ban&flags[j])){
        let projected=ban;
        for(const r of active[j])if((on&r.earlier)===r.earlier)projected|=r.drop;
        search(j+1,on|flags[j],projected,count+1);
      }
    }
    if(requiredTwelve===null)search(0,0n,blocked,0);
    else {
      let w=0n,b=blocked,k=0;
      for(let j=0;j<12;j++) if(BigInt(requiredTwelve)&flags[j]) {
        if(b&flags[j]) throw Error("Incompatible fixed physical pair");
        for(const r of active[j])if((w&r.earlier)===r.earlier)b|=r.drop;
        w|=flags[j];k++;
      }
      search(12,w,b,k);
    }
    return {nodes,words};
  }
}
function reverse45(w){let r=0n;for(let j=0n;j<45n;j++)if(w&(1n<<j))r|=1n<<(44n-j);return r;}
function choosePacking(left,core,possible) {
  const fixed=BigInt(left)|(BigInt(core)<<45n), live=BigInt(left)|(BigInt(possible)<<45n);
  const optional=BigInt(possible)^BigInt(core);
  const canonical=new Map();
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const row=[0,1,2,3].reduce((m,k)=>m|(1n<<BigInt(a+k*d)),0n);
    if((row&live)!==row)continue;
    const residual=(row&~fixed)>>45n;
    if((residual&optional)!==residual||!residual)throw Error("Invalid physical AP");
    const size=residual.toString(2).split("1").length-1;
    if(size<2)throw Error("Unexpected forbidden singleton");
    if(!canonical.has(residual))canonical.set(residual,{a,d,mask:Number(residual),size});
  }
  const rows=[...canonical.values()].sort((a,b)=>a.size-b.size||a.mask-b.mask);
  const need=Math.max(0,BigInt(possible).toString(2).split("1").length-1-19);
  function search(start,used,want){
    if(!want)return [];
    for(let i=start;i<=rows.length-want;i++){
      const r=rows[i],mask=BigInt(r.mask);
      if(used&mask)continue;
      const tail=search(i+1,used|mask,want-1);
      if(tail!==null)return [r,...tail];
    }
    return null;
  }
  return search(0,0n,need);
}
const report=JSON.parse(readFileSync(new URL("./physical.json",import.meta.url),"utf8"));
const valid=w=>{for(let d=1n;d<=29n;d++)if(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)))return false;return true};
const population=w=>w.toString(2).split("1").length-1;
const cores=Array.from({length:4096},(_,x)=>x).filter(w=>valid(BigInt(w))&&population(w)>=8);
assert.deepEqual(cores,report.all_8_of_12_masks);
const solve=prepareRight(maskedTwenty());
let instances=0,oppositeNodes=0,backNodes=0,high=0;
for(const entry of report.left_counts) {
  const result=solve(reverse45(BigInt(entry.core)),20);
  const lefts=result.words.map(([word,k])=>{assert.equal(k,20);return Number(reverse45(BigInt(word)))}).sort((a,b)=>a-b);
  assert.deepEqual(lefts,entry.left_words);assert.equal(result.nodes,entry.states);
  oppositeNodes+=result.nodes;
  const rhs=report.right_continuations_at_19.find(row=>row.core===entry.core).continuations;
  for(const [index,left] of lefts.entries()){
    instances++;
    const state=solve(BigInt(left),19,entry.core);
    const words=state.words.map(([w,k])=>[Number(w),k]).sort((a,b)=>a[0]-b[0]);
    assert.deepEqual({left,nodes:state.nodes,words},rhs[index]);
    assert.ok(words.every(([w,k])=>k===19 && valid(BigInt(left)|(BigInt(w)<<45n))));
    high+=words.length;
    backNodes+=state.nodes;
    const pack=report.packing.find(v=>v.core===entry.core&&v.left===left);
    function allowed(core){
      let p=0n,base=BigInt(left)|(BigInt(core)<<45n);
      for(let j=0n;j<45n;j++)if(valid(base|(1n<<(45n+j))))p|=1n<<j;
      return Number(p);
    }
    assert.equal(allowed(entry.core),pack.permitted);
    assert.deepEqual(choosePacking(left,entry.core,pack.permitted),pack.packing);
    if(pack.packing===null){
      const split=report.exceptional_split,bit=1n<<BigInt(split.j);
      assert.equal(BigInt(split.omit.permitted),BigInt(pack.permitted)^bit);
      assert.equal(BigInt(split.take.core),BigInt(pack.core)|bit);
      assert.equal(split.take.permitted,allowed(split.take.core));
      for(const e of [split.omit,split.take]){assert.ok(e.packing);assert.deepEqual(choosePacking(left,e.core,e.permitted),e.packing);}
    }
  }
}
assert.deepEqual([cores.length,instances,oppositeNodes,backNodes,high],[32,133,5466016,723,17]);
console.log(JSON.stringify({cores:cores.length,instances,oppositeNodes,backNodes,high}));

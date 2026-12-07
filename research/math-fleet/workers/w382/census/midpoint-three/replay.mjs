import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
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

function sparseThree(start,stop) {
 const solve=prepareRight(maskedTwenty());
 const pop=w=>w.toString(2).split('1').length-1;
 const xs=Array.from({length:4096},(_,i)=>i).filter(i=>pop(i)===3);
 const records=[];let front=0,back=0,selectors=0,partners=0;const rank={};
 for(const p of xs.slice(start,stop)){
   const first=solve(0n,21,p);front+=first.nodes;
   const cases=[];
   for(const [r,size]of first.words){
     const other=solve(reverse45(BigInt(r)),20);back+=other.nodes;
     selectors++;rank[size]=(rank[size]??0)+1;partners+=other.words.length;
     cases.push({right:Number(r),population:size,opposite_at_least_twenty:other.words.map(([w,c])=>[Number(reverse45(BigInt(w))),c])});
   }
   records.push({pattern:p,enumeration_nodes:first.nodes,cases});
 }
 return {start,stop,total_patterns:xs.length,selector_nodes:front,opposite_nodes:back,selectors,opposite_pairs:partners,rank,records};
}
const p=JSON.parse(readFileSync(process.argv[2], 'utf8'));
assert.deepEqual(sparseThree(p.start,p.stop),p);
console.log(JSON.stringify({patterns:p.stop-p.start,selectors:p.selectors,partners:p.opposite_pairs}));

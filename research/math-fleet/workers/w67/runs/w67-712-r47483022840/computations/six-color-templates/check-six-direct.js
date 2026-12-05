"use strict";
// Direct four-word obstruction check. A missing word is blocked exactly
// when it is the only absent unordered three-subword of some four-multiset.
function audit(masks) {
  const T=[],Q=[];for(let i=0;i<6;i++)for(let j=i;j<6;j++)for(let k=j;k<6;k++){
    if(i!==k)T.push(""+i+j+k);for(let l=k;l<6;l++)Q.push([i,j,k,l]);}
  const rows=[];for(const q of Q){const ts=q.map((_,i)=>T.indexOf(q.filter((_,j)=>j!==i).join("")));
    if(ts.some(t=>t<0))continue;let L=0,H=0;for(const t of ts){if(t<25)L|=1<<t;else H|=1<<(t-25);}rows.push([L,H]);}
  const mask=(1<<25)-1,missing={},hist={};let excluded=0,weighted=0,scanned=0;
  for(const [m,size] of masks){const L=m%2**25,H=Math.floor(m/2**25),proofs=new Uint16Array(50);let bl=0,bh=0;
    for(const [l,h] of rows){const a=l&~L,b=h&~H;
      if(!a&&!b)throw Error("contains tetrahedron: "+m);
      if(!b&&!(a&(a-1))){bl|=a;proofs[31-Math.clz32(a)]++;}
      if(!a&&!(b&(b-1))){bh|=b;proofs[25+31-Math.clz32(b)]++;}}
    if((L|bl)!==mask||(H|bh)!==mask)throw Error("can add a word: "+m);
    let count=0;for(const a of proofs)if(a){count++;hist[a]=(hist[a]||0)+1;}
    excluded+=count;weighted+=size*count;missing[count]=(missing[count]||0)+1;scanned+=rows.length;
  }return {representatives:masks.length,raw_nontrivial_four_multisets:rows.length,
    word_blocking_conditions_scanned:scanned,certified_missing_word_additions:excluded,
    orbit_weighted_missing_word_additions:weighted,witness_count_histogram:hist,
    missing_word_count_histogram:missing};
}
const fs=require("node:fs");
const rows=fs.readFileSync(process.argv[2]||"six-colour-maximal-representatives.tsv","ascii").trim().split("\n").slice(1).map(line=>line.split("\t").map(Number));
const result=audit(rows);
if(result.representatives!==41138||result.certified_missing_word_additions!==1157355||result.orbit_weighted_missing_word_additions!==818405680)throw Error("incorrect census totals");
console.log(JSON.stringify(result,null,2));

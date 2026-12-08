"use strict";
const fs=require("node:fs"),crypto=require("node:crypto");
const caseData=JSON.parse(fs.readFileSync(require("node:path").join(__dirname,"counts.json"),"utf8"));
const source=fs.readFileSync(process.argv[2]);
if(crypto.createHash("sha256").update(source).digest("hex")!==caseData.new_sha256)throw Error("wrong source bytes");
function makeHalves(n){
  const groups=Array.from({length:n+1},()=>[]),triples=Array.from({length:n},(_,p)=>{
    const masks=[];for(let d=1;3*d<=p;d++)masks.push(2**(p-d)+2**(p-2*d)+2**(p-3*d));return masks;
  });
  function recur(mask,start,size){groups[size].push(mask);for(let p=start;p<n;p++)if(triples[p].every(row=>(mask&row)!==row))recur(mask+2**p,p+1,size+1);}
  recur(0,0,0);return groups;
}
/** Count rank 23 on [0,45) by a separate 22+23 meet in the middle.
 * The local halves enumerate all subsets by largest site. A cross-AP
 * forbids precisely a pair of its left and right physical masks.
 */
function enumerateLeft23(){
  const first=makeHalves(22),last=makeHalves(23),cross=new Map();
  for(let a=0;a<22;a++)for(let d=1;a+3*d<45;d++){
    if(a+3*d<22)continue;let left=0,right=0;
    for(let j=0;j<4;j++){const x=a+j*d;if(x<22)left|=1<<x;else right|=1<<(x-22);}
    if(!cross.has(right))cross.set(right,[]);
    cross.get(right).push(left);
  }
  const result=[],counts=[];
  for(let leftRank=0;leftRank<first.length;leftRank++){
    const lefts=first[leftRank],rights=last[23-leftRank]||[];
    if(!lefts.length||!rights.length)continue;
    const width=Math.ceil(rights.length/32),rows=[];
    for(const [required,leftMasks] of cross){
      const blocked=new Uint32Array(width);let mass=0;
      for(let i=0;i<rights.length;i++)if((rights[i]&required)===required){blocked[i>>>5]|=1<<(i%32);mass++;}
      rows.push({mass,blocked,leftMasks});
    }
    rows.sort((a,b)=>b.mass-a.mass);
    let matches=0;
    for(const mask of lefts){
      const active=[];
      for(const row of rows)if(row.leftMasks.some(required=>(mask&required)===required))active.push(row.blocked);
      for(let k=0;k<width;k++){
        let candidates=-1;
        for(let r=0;candidates&&r<active.length;r++)candidates&=~active[r][k];
        while(candidates){
          const bit=candidates&-candidates,idx=32*k+31-Math.clz32(bit);
          if(idx<rights.length){result.push(mask+2**22*rights[idx]);matches++;}
          candidates&=~bit;
        }
      }
    }
    counts.push({left_rank:leftRank,right_rank:23-leftRank,left_candidates:lefts.length,
      right_candidates:rights.length,matches});
  }
  result.sort((a,b)=>a-b);return {words:result,by_split:counts};
}


const descend=function(rank,useCaps){const caps=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14];const bits=(1n<<45n)-1n;const count=x=>{let c=0;while(x){x&=x-1n;c++}return c};let suffixes=0, suffixCalls=0,frontCalls=0,tripleSteps=0;const words=[];const banned=w=>{let val=0n;for(let d=1n;d<=14n;d++){val|=(w>>d)&(w>>(2n*d))&(w>>(3n*d));tripleSteps++;}return val};function search(start,n,k,w,b,tail,finish){if(tail)suffixCalls++;else frontCalls++;if(k===0){finish(w);return};if(n===0||k>n||(useCaps&&k>caps[n]))return;let live=(bits^b)>>BigInt(start)&((1n<<BigInt(n))-1n);if(count(live)<k)return;const j=start+n-1,mask=1n<<BigInt(j);search(start,n-1,k,w,b,tail,finish);if((mask&b)===0n){const v=w|mask;search(start,n-1,k-1,v,banned(v),tail,finish)}}search(22,23,rank,0n,0n,true,tail=>{suffixes++;search(0,22,23-rank,tail,banned(tail),false,w=>words.push(Number(w)))});return {rank,useCaps,suffixes,suffixCalls,frontCalls,tripleSteps,words:words.sort((a,b)=>a-b)}};
const reference=enumerateLeft23(),covered=new Set(),summary=[];
const rank=w=>BigInt(Math.floor(w/2**22)).toString(2).split("1").length-1;
const reverse=w=>Number(BigInt("0b"+BigInt(w).toString(2).padStart(45,"0").split("").reverse().join("")));
for(const n of [12,13,14]){const data=descend(n,true),truth=reference.words.filter(w=>rank(w)===n);if(JSON.stringify(data.words)!==JSON.stringify(truth))throw Error("rank "+n+" differs");for(const w of truth){covered.add(w);covered.add(reverse(w));}const {words,...counts}=data;summary.push({...counts,terminals:words.length});}
if(covered.size!==2892||reference.words.some(w=>!covered.has(w))||JSON.stringify(summary)!==JSON.stringify(caseData.rank_data))throw Error("physical coverage mismatch");
console.log(JSON.stringify({covered:covered.size,rank_data:summary}));

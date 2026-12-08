const fs=require("node:fs");
const {exactE142Continuation,splitSubsets}=require("../candidate-geometry.cjs");
const capacities=[0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
function physical45(word){const lo=word|0,hi=Math.floor(word/2**32);function shifted(d){return d<32?((lo>>>d)|(hi<<(32-d))):hi>>>(d-32);}for(let d=1;3*d<45;d++){if((lo&shifted(d)&shifted(2*d)&shifted(3*d))||(d<=4&&(hi&(hi>>>d)&(hi>>>(2*d))&(hi>>>(3*d)))))return false;}return true;}


function packedVisit(leftRank, suffixRank, tails, capacities, evaluate) {
  const columns=Array.from({length:23},()=>new Uint32Array(Math.ceil(tails.length/32)));
  for(let i=0;i<tails.length;i++) {
    if (i && tails[i-1]>=tails[i]) throw Error("suffix words must be in the increasing order of PhysicalTailPool.decode");
    for(let bits=tails[i];bits;bits &= bits-1) {
      const j=31-Math.clz32(bits & -bits);
      columns[j][i>>>5] |= 1<<(i&31);
    }
  }
  const all=(1n<<BigInt(tails.length))-1n;
  const packed=columns.map(words=>{
    let value="";
    for(let i=words.length-1;i>=0;i--) value+=words[i].toString(16).padStart(8,"0");
    return BigInt("0x"+(value||"0"));
  });
  const rules=Array.from({length:22},(_,j)=>{
    const result=[];
    for(let d=1;d<15 && j+3*d<45;d++) {
      if(j+3*d<22) continue;
      let low=0, rejected=all;
      for(let t=0;t<4;t++) {
        const q=j+t*d;
        if(q<22) low|=1<<q; else rejected &= packed[q-22];
      }
      if(rejected) result.push({low,rejected});
    }
    return result;
  });
  let calls=0,sufficient=0,empty=0,outOfSites=0,tooSmall=0,tested=0,filtered=0,blocked=0;
  let rightStates=0,rightRoots=0,maxDepth=0,maxRight=0,worstWord=0;
  const physicalHistogram=Array(64).fill(0);
  function pop(v) {
    v-=v>>>1&0x55555555;
    v=(v&0x33333333)+(v>>>2&0x33333333);
    return Math.imul((v+(v>>>4))&0x0f0f0f0f,0x01010101)>>>24;
  }
  function available(front,n) {
    let forbidden=0;
    for(let d=1;3*d<22;d++) forbidden|=(front>>>d)&(front>>>(2*d))&(front>>>(3*d));
    return ((1<<n)-1)&~forbidden;
  }
  function scan(front,live) {
    // PackedLeft.scan starts with the highest set bit of the remaining suffix ID mask.
    if (!live) return;
    const hex=live.toString(16);
    let groupLength=hex.length%8 || 8;
    let end=groupLength;
    for(let start=0;start<hex.length;start=end,end+=8) {
      let bits=parseInt(hex.slice(start,end),16)>>>0;
      const base=4*(hex.length-end);
      while(bits) {
        const j=31-Math.clz32(bits);
        const word=front+tails[base+j]*2**22;
        const verdict=evaluate(word);
        if(!verdict.ok) throw Error("uncovered board "+word);
        tested++;physicalHistogram[word%64]++;
        rightStates+=verdict.states;rightRoots+=Number(verdict.states===1);
        maxDepth=Math.max(maxDepth,verdict.depth);
        if(verdict.states>maxRight) {maxRight=verdict.states;worstWord=word;}
        bits=(bits^(1<<j))>>>0;
      }
    }
  }
  function visit(n,front,k,live) {
    calls++;
    if(k===0){sufficient++;scan(front,live);return;}
    if(n===0){outOfSites++;return;}
    if(!live){empty++;return;}
    const usable=available(front,n);
    if(Math.min(capacities[n],pop(usable))<k){tooSmall++;return;}
    const j=n-1,bit=1<<j;
    visit(j,front,k,live);
    if(!(usable&bit)){blocked++;return;}
    const next=front|bit;
    for(const rule of rules[j]) if((next&rule.low)===rule.low) {
      live^=live&rule.rejected;
      filtered++;
    }
    visit(j,next,k-1,live);
  }
  visit(22,0,leftRank-suffixRank,all);
  return {left_rank:leftRank,suffix_rank:suffixRank,suffixes:tails.length,packed_visit_calls:calls,
    zero_need:sufficient,empty_live:empty,out_of_sites:outOfSites,capacity_cuts:tooSmall,
    prefix_sites_blocked:blocked,applied_crossing_filters:filtered,accepted_left_words:tested,
    right_states:rightStates,right_roots:rightRoots,max_right_depth:maxDepth,max_right_states:maxRight,
    heaviest_word:worstWord,least_six_bit_counts:physicalHistogram};
}
const [leftArgument,sourcePath,mode="full"] = process.argv.slice(2);
const left=Number(leftArgument);
if (![21,22,23].includes(left) || !sourcePath || !["geometry","full"].includes(mode)) throw Error("Usage: node packed-visit.cjs 21|22|23 exact-Hx.lean [geometry|full]");
const source=fs.readFileSync(sourcePath,"utf8");
for(const marker of ["let p := PhysicalTailPool.family k","visit p (rules p) test 22 0","def scan (accept : Nat → Bool)","!(board.testBit n) || visit p rows test n insert k (filterRows insert (rows n) live)"]) {
  if(!source.includes(marker)) throw Error("unexpected canonical left kernel at "+marker);
}
const judge=mode==="full"?exactE142Continuation(source,40-left):()=>({ok:true,states:0,depth:0});
const first=left-13;
const tails=splitSubsets(23,first,14);
const rows=[];
for(let k=first;k<=14;k++) {
  rows.push(packedVisit(left,k,tails[k],capacities,word=>{
    if(!physical45(word)) throw Error("non-free emitted physical word "+word);
    return judge(word);
  }));
}
console.log(JSON.stringify(rows,null,2));

"use strict";
function pop32(x){x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return Math.imul((x+(x>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
function includes(word,part){const lo=part|0,hi=Math.floor(part/2**32);return ((word|0)&lo)===lo&&(Math.floor(word/2**32)&hi)===hi;}
function deletionPriorities(current,words,assigned) {
  const lo=current|0,hi=Math.floor(current/2**32),scores=new Float64Array(45),scale=[0,5000,230,13,1,0.06];
  for(const w of words) {
    let a=lo&~(w|0),b=hi&~Math.floor(w/2**32);
    const distance=pop32(a)+pop32(b);
    if(!distance||distance>=scale.length)continue;
    const weight=scale[distance]*(assigned.has(w)?1:3);
    while(a){const bit=a&-a,j=31-Math.clz32(bit);scores[j]+=weight;a^=bit;}
    while(b){const bit=b&-b,j=31-Math.clz32(bit);scores[j+32]+=weight;b^=bit;}
  }
  return Array.from({length:45},(_,j)=>j).filter(j=>Math.floor(current/2**j)%2)
    .sort((a,b)=>scores[b]-scores[a]||a-b);
}
function compress(archive,geometry,capped,check,codec,goal,limitRoots,initial=[]) {
  const ordered=archive.slice().sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
  const words=archive.map(x=>x[0]),assigned=new Map(),roots=initial.slice();
  const caps=Array.from({length:46},(_,i)=>i),zero={a:0,n:0,cap:0};
  function assign(row){
    for(const w of words)if(!assigned.has(w)&&includes(w,row.core))assigned.set(w,row.core);
  }
  for(const c of roots)assign(c);
  const attempts={tried:0,rejected:0,too_costly:0,success:0};
  for(const [word,packed] of ordered) {
    if(assigned.has(word))continue;
    if(roots.length-initial.length>=limitRoots)break;
    const init=codec.decodeTree(packed);
    let core=word,tree=init;
    const threshold=Math.max(48,Math.min(250,check(word,goal,zero,init,caps).nodes));
    const tried=new Set();
    for(;;){
      let changed=false;
      for(const j of deletionPriorities(core,words,assigned)) {
        const test=core-2**j;
        if(tried.has(test))continue;
        tried.add(test);attempts.tried++;
        let next;
        try{next=capped(geometry(test),[0,0],0,goal,threshold);}
        catch(e){if(e.message!=="omission search budget exceeded")throw e;attempts.too_costly++;continue;}
        if(!next.tree){attempts.rejected++;continue;}
        attempts.success++;
        core=test;tree=next.tree;changed=true;break;
      }
      if(!changed)break;
    }
    const encoded=codec.encodeTree(tree);
    const actual=check(core,goal,zero,codec.decodeTree(encoded),caps),before=assigned.size;
    const reply={origin:word,core,rank:pop32(core|0)+pop32(Math.floor(core/2**32)),encoded,
      nodes:actual.nodes,physical_progressions:actual.physical_progressions,physical_sites:actual.physical_sites,depth:actual.max_depth};
    assign(reply);reply.new_words=assigned.size-before;
    roots.push(reply);
  }
  return {roots,covered:assigned.size,all:words.length,assigned:[...assigned],attempts};
}
module.exports={compress,includes};
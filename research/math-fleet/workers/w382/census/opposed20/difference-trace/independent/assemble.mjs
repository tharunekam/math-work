import {forbidden,population32,reflect45} from './frontier.mjs';

function coversExactly(rows) {
  const forced=rows.filter(m=>population32(m)===1).reduce((a,m)=>a|m,0);
  const available=(2**29-1)^forced;
  const bits=[];
  for(let d=0;d<29;d++)if(available&(1<<d))bits.push(1<<d);
  if(bits.length>23)throw Error('missing the six independently verified singleton witnesses');
  const states=1<<bits.length, bad=new Uint8Array(states);
  for(const m of rows)if(!(m&forced)){
    let small=0;bits.forEach((b,i)=>{if(m&b)small|=1<<i});
    bad[small]=1;
  }
  for(let b=1;b<states;b*=2)for(let first=0;first<states;first+=2*b){
    for(let i=0;i<b;i++)bad[first+b+i]|=bad[first+i];
  }
  let best=30;const winners=[];
  for(let s=0;s<states;s++)if(!bad[(states-1)^s]){
    const size=population32(s)+population32(forced);
    if(size>best)continue;
    if(size<best){best=size;winners.length=0;}
    let full=forced;bits.forEach((b,i)=>{if(s&(1<<i))full|=b;});
    winners.push(full);
  }
  let branches=0,branchBest=best,branchWinners=[];
  function search(chosen,available,remaining) {
    branches++;
    const size=population32(chosen);
    if(size>branchBest)return;
    if(!remaining.length){
      if(size<branchBest){branchBest=size;branchWinners=[];}
      branchWinners.push(chosen);return;
    }
    let candidates=0,width=30,disjoint=0,lower=0;
    for(const row of remaining){
      const options=row&available;
      if(!options)return;
      const n=population32(options);
      if(n<width){width=n;candidates=options;}
      if(!(disjoint&options)){disjoint|=options;if(size+(++lower)>branchBest)return;}
    }
    for(let x=candidates;x;x&=x-1){
      const b=x&-x;
      available&=~b;
      search(chosen|b,available,remaining.filter(row=>!(row&b)));
    }
  }
  search(forced,available,rows.filter(row=>!(row&forced)));
  winners.sort((a,b)=>a-b);branchWinners.sort((a,b)=>a-b);
  if(branchBest!==best||JSON.stringify(winners)!==JSON.stringify(branchWinners))throw Error('independent cover mismatch');
  return {minimum:best,winners,forced,optional_subsets:states,independent_branch_nodes:branches};
}

function shift(lo,hi,k){
  if(!k)return lo;
  return k<32 ? (lo>>>k)|(hi<<(32-k)) : hi>>>(k-32);
}
function freeHalf(word) {
  const lo=word|0,hi=Math.floor(word/2**32);
  for(let d=1;d<=14;d++){
    if(lo&shift(lo,hi,d)&shift(lo,hi,2*d)&shift(lo,hi,3*d))return false;
    if(3*d<13 && (hi&(hi>>>d)&(hi>>>(2*d))&(hi>>>(3*d))))return false;
  }
  return true;
}
function word64(view,offset){
  return view.getUint32(offset,true)+2**32*view.getUint32(offset+4,true);
}
function setWord64(view,offset,word){
  view.setUint32(offset,word>>>0,true);
  view.setUint32(offset+4,Math.floor(word/2**32),true);
}

export function assemble(parts,hash) {
  if(parts.length!==64)throw Error('expected 64 disjoint border intervals');
  const counts=[0,0,0,0,0,0],firstSteps=Array(29).fill(0),heads=[],localMin=new Map();
  let checksum=0n;
  for(const [i,p] of parts.entries()) {
    const {bytes,stats,minimal}=p;
    if(stats.low!==65536*i||stats.high!==65536*(i+1)||bytes.length!==16*stats.nr||
       hash(bytes)!==stats.canonical_sha256)throw Error('border bytes '+i);
    const fields=['words20','revWords','forward','separate','compared','nr'];
    fields.forEach((key,k)=>counts[k]+=stats[key]);
    checksum+=BigInt(stats.fp);stats.bins.forEach((n,k)=>firstSteps[k]+=n);
    for(const [m,,l,r] of minimal){const old=localMin.get(m);
      if(!old||l<old[0]||l===old[0]&&r<old[1])localMin.set(m,[l,r]);}
    if(!bytes.length)continue;
    const v=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
    heads.push({v,i:0,n:stats.nr,low:stats.low,high:stats.high,l:word64(v,0),r:word64(v,8)});
  }
  const expected=[111180498,43664460,13147146896,2454508604,6827387261,2892294];
  if(JSON.stringify(counts)!==JSON.stringify(expected)||checksum%2n**64n!==18315422863504416149n)
    throw Error('original counters');
  const bytes=new Uint8Array(16*counts[5]),out=new DataView(bytes.buffer);
  const before=(a,b)=>a.l<b.l||a.l===b.l&&a.r<b.r;
  function heapDown(i){
    for(;;){let child=2*i+1;if(child>=heads.length)return;
      if(child+1<heads.length&&before(heads[child+1],heads[child]))child++;
      if(!before(heads[child],heads[i]))return;
      [heads[i],heads[child]]=[heads[child],heads[i]];i=child;
    }
  }
  for(let i=heads.length>>1;i--;)heapDown(i);
  const ranges=[];
  for(let d=1;d<=29;d++){
    const a=Math.max(0,45-2*d),b=Math.min(44-d,89-3*d);
    ranges.push([a,a+d,a+2*d-45,a+3*d-45,(1<<(b-a+1))-1]);
  }
  const leftPairs=new Uint32Array(29), menus=new Map(), checkedSteps=Array(29).fill(0);
  let prevLeft=-1,prevRight=-1,offset=0,leftBan=0,leftFront=0,checkedSum=0n;
  while(heads.length){
    const row=heads[0],{l,r}=row;
    if(l<prevLeft||l===prevLeft&&r<=prevRight)throw Error('duplicate or out of order');
    if(l!==prevLeft){
      const lo=l|0,hi=Math.floor(l/2**32);
      if(l>=2**45||population32(lo)+population32(hi)!==21||!freeHalf(l))throw Error('invalid left');
      leftBan=forbidden(l);leftFront=reflect45(l)%(2**22);
      ranges.forEach(([a,b,,,allowed],i)=>leftPairs[i]=shift(lo,hi,a)&shift(lo,hi,b)&allowed);
    }
    const physical=reflect45(r),front=physical%(2**22),lo=physical|0,hi=Math.floor(physical/2**32);
    if(r>=2**45||population32(lo)+population32(hi)!==20||!freeHalf(r)||
       front<row.low||front>=row.high||(leftBan&front)||(forbidden(r)&leftFront))throw Error('invalid right');
    let m=0;
    for(let k=0;k<29;k++){
      if(!leftPairs[k])continue;
      const t=ranges[k],hits=leftPairs[k]&shift(lo,hi,t[2])&shift(lo,hi,t[3]);
      if(!hits)continue;
      if(!m){
        const a=t[0]+31-Math.clz32(hits&-hits);
        checkedSteps[k]++;checkedSum+=BigInt(l+97*r+193*a+k+1);
      }
      m|=1<<k;
    }
    if(!m)throw Error('progression-free 41-point row');
    const seen=menus.get(m);
    if(seen)seen[0]++;else menus.set(m,[1,l,r]);
    setWord64(out,offset,l);setWord64(out,offset+8,r);offset+=16;prevLeft=l;prevRight=r;
    if(++row.i===row.n){
      const last=heads.pop();if(heads.length)heads[0]=last;
    }else{row.l=word64(row.v,16*row.i);row.r=word64(row.v,16*row.i+8);}
    heapDown(0);
  }
  if(offset!==bytes.length||JSON.stringify(checkedSteps)!==JSON.stringify(firstSteps)||
     checkedSum%2n**64n!==checksum%2n**64n)throw Error('independent physical mismatch');
  const ordered=[...menus.keys()].sort((a,b)=>population32(a)-population32(b)||a-b);
  const minimal=[];
  for(const m of ordered)if(!minimal.some(row=>(row[0]&m)===row[0])){
    const [n,l,r]=menus.get(m),old=localMin.get(m);
    if(!old||old[0]!==l||old[1]!==r)throw Error('unreconciled minimal witness');
    minimal.push([m,n,l,r]);
  }
  const optimum=coversExactly(minimal.map(r=>r[0]));
  return {bytes,menus,minimal,summary:{counts,smallest_steps:firstSteps,
    fingerprint:String(checksum%2n**64n),canonical_sha256:hash(bytes),canonical_bytes:bytes.length,
    distinct_menus:menus.size,minimal_menus:minimal.length,...optimum}};
}

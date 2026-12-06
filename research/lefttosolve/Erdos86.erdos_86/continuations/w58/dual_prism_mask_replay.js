// node dual_prism_mask_replay.js
"use strict";
const assert=(p,s)=>{if(!p)throw Error(s);};
const seq=n=>Array.from({length:n},(_,i)=>i);
const bits=a=>a.reduce((v,b,i)=>b?v|(1n<<BigInt(i)):v,0n);
const has=(a,i)=>Boolean(a & (1n<<BigInt(i)));
const drop=a=>a&(a-1n);
const atMostOne=a=>drop(a)===0n;
const fixed=(x,u)=>((x>>(u>>1))&1)===(u&1);
const moves=(i,[u,v])=>i!==(u>>1)&&i!==(v>>1);
const dual=seq(8).flatMap(u=>seq(8).filter(v=>u<v&&(u>>1)!==(v>>1)).map(v=>[u,v]));
const bases=seq(16).flatMap(x=>seq(4).filter(i=>!((x>>i)&1)).map(i=>[x,i]));
const labels=dual.map(t=>{
  const [i,j]=seq(4).filter(i=>moves(i,t));
  const x=t.reduce((v,u)=>v|((u&1)<<(u>>1)),0);
  return {t,i,j,x};
});
const corner=seq(16).map(x=>bits(dual.map(([u,v])=>fixed(x,u)&&fixed(x,v))));
const denied=seq(8).flatMap(u=>seq(4).map(i=>bits(dual.map(t=>t.includes(u)&&!moves(i,t)))));
const walls=bases.map(([x,i])=>bits(seq(8).flatMap(u=>seq(4).map(j=>j===i&&(u>>1)!==i&&fixed(x,u)))));
const outlines=dual.map(t=>bits(bases.map(([x,i])=>t.every(s=>fixed(x,s))&&moves(i,t))));
const profile=a=>{
  const sides=bits(denied.map(d=>(a&d)===0n));
  const avail=bits(corner.map(c=>atMostOne(a&c)));
  const rungs=bits(bases.map(([x,i],j)=>has(avail,x)&&has(avail,x+(1<<i))&&(sides&walls[j])===walls[j]));
  return {faces:a,sides,rungs};
};
const signature=[...seq(8).map(u=>(15n << BigInt(4*u)))];
function compatible(a,b){
  return signature.every(s=>((a.sides&b.sides)&s)!==0n) &&
    outlines.every((m,i)=>!has(a.faces^b.faces,i)||((a.rungs&b.rungs)&m)!==0n);
}
function edgeID(n,x,i){
  const lo=x&((1<<i)-1),hi=x>>(i+1);
  return i*(1<<(n-1))+lo+(hi<<i);
}
function face(H,n,x,i,j){
  return [edgeID(n,x,i),edgeID(n,x,j),edgeID(n,x^(1<<i),j),edgeID(n,x^(1<<j),i)].reduce((s,k)=>s+Number(has(H,k)),0);
}
function allFaces(n){
  const a=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<(1<<n);x++)
    if(!(x&((1<<i)|(1<<j))))a.push([i,j,x]);
  return a;
}
function parity(x){let p=0;for(;x;x&=x-1)p^=1;return p;}
function extend(H,n){
  const arr=[];
  for(let i=0;i<=n;i++)for(let x=0;x<(1<<(n+1));x++)if(!(x&(1<<i)))
    arr.push(i===n?Boolean(parity(x)):has(H,edgeID(n,x&((1<<n)-1),i)));
  return bits(arr);
}
function relocate(H,p){
  let out=0n;
  for(let i=0;i<5;i++)for(let x=0;x<32;x++)if(!(x&(1<<i))&&has(H,edgeID(5,x,i))){
    const y=p.reduce((a,v,j)=>a|(((x>>j)&1)<<v),0);
    out|=1n<<BigInt(edgeID(5,y,p[i]));
  }
  return out;
}
const f3=allFaces(3),f5=allFaces(5);
const rawBit=(w,i)=>Boolean((w>>i)&1);
let encodedRows=0, scatterBits=0, actualEncodedRows=0, actualStarChecks=0, chartFaceReads=0, threeCubeRuleChecks=0;
const localEdges=[[0,1],[0,2],[1,3],[2,3],[4,5],[4,6],[5,7],[6,7],[0,4],[1,5],[2,6],[3,7]];
const localRows=[[0,1,2,3],[4,5,6,7],[0,8,9,4],[1,8,10,5],[2,9,11,6],[3,10,11,7]];
const fixedSigns=[4,5,2,0,1,3];
const locals=[[0,1,2,3],[4,5,6,7],[0,1,4,5],[0,2,4,6],[1,3,5,7],[2,3,6,7]];
function slotIndices(mark,omit){return seq(24).filter(c=>c!==mark&&moves(omit,dual[c]));}
function scatter(mark,indices,raw){
  return indices.reduce((m,c,j)=>rawBit(raw,j)?m|(1n<<BigInt(c)):m,1n<<BigInt(mark));
}
for(const [mark,axes] of [[20,[0,1]],[0,[2,3]]])for(const omit of axes){
  const idx=slotIndices(mark,omit);assert(idx.length===11,"relative encoding width");
  for(let raw=0;raw<2048;raw++){
    const mask=scatter(mark,idx,raw);++encodedRows;
    assert(raw===idx.reduce((w,c,j)=>w|(Number(has(mask,c))<<j),0),"reverse gather");
    for(let j=0;j<24;j++){
      const pos=idx.indexOf(j);
      assert(has(mask,j)===(j===mark||(pos!==-1&&rawBit(raw,pos))),"scatter formula");++scatterBits;
    }
  }
}
for(let m=0;m<4096;m++){
  const counts=localRows.map(row=>row.reduce((c,i)=>c+Number(rawBit(m,i)),0));
  const holes=seq(6).filter(j=>counts[j]===0);
  if(counts.some(c=>c===2||c===4))continue;
  if(seq(8).some(v=>holes.filter(j=>locals[j].includes(v)).length>2))continue;
  assert(holes.length===0||holes.length===2,"three-cube rule");++threeCubeRuleChecks;
}
const chart=seq(8).flatMap(u=>[0,1].map(upper=>{
  const free=seq(4).filter(i=>i!==(u>>1));
  const lift=v=>upper*16+((u&1)<<(u>>1))+free.reduce((x,i,j)=>x+(((v>>j)&1)<<i),0);
  const edgeIDs=localEdges.map(([v,w])=>{const x=lift(v),y=lift(w);return edgeID(5,x,Math.log2(x^y));});
  const faces=fixedSigns.map(s=>{const v=2*free[s>>1]+(s&1);
    const idx=dual.findIndex(t=>t[0]===Math.min(v,u)&&t[1]===Math.max(v,u));assert(idx!==-1,"facet dual ID");return idx;});
  assert(new Set(faces).size===6 && dual.every((t,i)=>faces.includes(i)===t.includes(u)),"whole dual star");
  return {u,upper,edgeIDs,faces};
}));
let seeds=0,examples=0,unequal=0,certifiedEmpty=0,capacityChecks=0,sideAxisChecks=0;
const seen=new Set();
for(let h=0;h<4096;h++){
  const counts=f3.map(([i,j,x])=>face(BigInt(h),3,x,i,j));
  if(counts.some(c=>c===2||c===4))continue;
  const empty=f3.filter((_,j)=>counts[j]===0);
  if(seq(8).some(v=>empty.filter(([i,j,x])=>(v&~((1<<i)|(1<<j)))===x).length>2))continue;
  ++seeds;
  const lifted=extend(extend(BigInt(h),3),4);
  for(const d of seq(5)){
    const p=seq(5);[p[4],p[d]]=[p[d],p[4]];
    const H=relocate(lifted,p);
    if(seen.has(H))continue;
    seen.add(H);++examples;
    const cells=f5.map(([i,j,x])=>face(H,5,x,i,j));
    assert(cells.every(c=>c===0||c===1||c===3),"inadmissible lift");
    const holes=f5.filter((_,j)=>cells[j]===0);
    for(let v=0;v<32;v++)assert(holes.filter(([i,j,x])=>(v&~((1<<i)|(1<<j)))===x).length<=2,"lift incidence");
    const flags=[0,16].map(shift=>labels.map(({i,j,x})=>face(H,5,x+shift,i,j)===0));
    const [A,B]=flags.map(f=>profile(bits(f)));
    for(const {u,upper,edgeIDs,faces} of chart){
      const word=edgeIDs.reduce((m,id,j)=>m|(Number(has(H,id))<<j),0);
      const hole=localRows.map(row=>!row.some(e=>rawBit(word,e)));
      for(let j=0;j<6;j++){assert(hole[j]===flags[upper][faces[j]],"actual star readback");++chartFaceReads;}
      assert([0,2].includes(hole.filter(Boolean).length),"actual graph star count");++actualStarChecks;
    }
    for(const [upper,f] of flags.entries()){
      const mark=upper?0:20, axes=upper?[2,3]:[0,1];
      if(!f[mark])continue;
      const allowed=axes.filter(i=>f.every((v,c)=>!v||moves(i,dual[c])));
      assert(allowed.length>0,"lift common axis");
      for(const omit of allowed){
        const idx=slotIndices(mark,omit),raw=idx.reduce((s,c,j)=>s|(Number(f[c])<<j),0);
        assert(scatter(mark,idx,raw)===bits(f),"graph relative encoding");++actualEncodedRows;
      }
    }
    assert(compatible(A,B),"incompatible graph");
    const sideCommon=seq(8).map(u=>{
      const incident=holes.filter(([i,j,x])=>i!==(u>>1)&&j!==(u>>1)&&fixed(x,u));
      return seq(5).filter(s=>incident.every(([i,j])=>i===s||j===s));
    });
    assert(sideCommon.every(s=>s.length),"side facet lacks common axis");
    for(const [m,P] of [A,B].entries()){
      for(let u=0;u<8;u++)for(let i=0;i<4;i++){
        const eligible=labels.every(({t},j)=>!flags[m][j]||!t.includes(u)||moves(i,t));
        assert(has(P.sides,4*u+i)===eligible,"side bit");++sideAxisChecks;
      }
      for(const [j,[x,i]] of bases.entries()){
        const low=[x,x+(1<<i)].every(v=>labels.filter(({t},c)=>flags[m][c]&&t.every(u=>fixed(v,u))).length<=1);
        const ok=seq(8).every(u=>(u>>1)===i||!fixed(x,u)||has(P.sides,4*u+i));
        assert(has(P.rungs,j)===(low&&ok),"rung bit");++capacityChecks;
      }
    }
    for(const [j,{t}] of labels.entries())if(flags[0][j]!==flags[1][j]){
      ++unequal;
      const witnesses=bases.flatMap(([x,i],e)=>t.every(s=>fixed(x,s))&&moves(i,t)&&face(H,5,x,i,4)===0?[e]:[]);
      assert(witnesses.length>0&&witnesses.every(e=>has(A.rungs&B.rungs,e)),"empty wall is not eligible");
      certifiedEmpty+=witnesses.length;
    }
  }
}
console.log(JSON.stringify({threeCubeSeeds:seeds,distinctFiveCubeGraphs:examples,sideAxisChecks,capacityChecks,unequalHorizontalFlags:unequal,actualEligibleWallWitnesses:certifiedEmpty,encodedRows,scatterBits,actualEncodedRows,actualStarChecks,chartFaceReads,threeCubeRuleChecks},null,2));

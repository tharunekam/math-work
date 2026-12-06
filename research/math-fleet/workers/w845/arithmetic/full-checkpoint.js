"use strict";
const {projectedSearch}=require("./projected-search-lifts.js");

// For an odd horizon 2K+1 the four even factors only need degrees 0..K.
function buildEvenTrie(K) {
  function vertex(){return {children:new Map(),multiplicity:0};}
  const root=vertex();
  const signs=Array.from({length:5},()=>new Int8Array(K+1));
  const partial=Array.from({length:5},()=>new Int32Array(K+1));
  for(let k=0;k<=4;++k) signs[k][0]=partial[k][0]=1;
  let vectors=0, assignments=0;
  function visit(m,node) {
    if(m>K) {
      if(node.multiplicity===0) ++vectors;
      ++node.multiplicity; ++assignments; return;
    }
    const base=[0,0,0,0,0], fresh=[];
    let drift=0;
    for(let k=1;k<=4;++k) {
      if(m%k===0) fresh.push(k);
      for(let j=1;j*k<m;++j) base[k]+=signs[k][j]*partial[k-1][m-k*j];
      drift+=base[k];
    }
    for(let mask=0;mask<2**fresh.length;++mask) {
      let coefficient=drift;
      fresh.forEach((k,j)=>{signs[k][m/k]=(mask>>j)&1?-1:1;coefficient+=signs[k][m/k];});
      for(let k=1;k<=4;++k)
        partial[k][m]=partial[k-1][m]+base[k]+(m%k===0?signs[k][m/k]:0);
      if(!node.children.has(coefficient)) node.children.set(coefficient,vertex());
      visit(m+1,node.children.get(coefficient));
    }
  }
  visit(1,root);
  return {root,vectors,assignments};
}

function checkpoint(K) {
  if(!Number.isInteger(K) || K<1 || K>10) throw Error("validated range 1..10");
  const N=2*K+1, weights=[1,3,5,7,9], even=buildEvenTrie(K);
  let projected=0, compatible=0, lifts=0, compatibleLifts=0, full=0;
  const ids=[];
  function terminal(lists) {
    let found=false;
    const partial=Array.from({length:6},()=>new Int32Array(N+1));
    partial[0][0]=1;
    function choose(i) {
      if(i===5) {
        for(const flat of lists[5]) {
          ++lifts;
          const z=[1]; let node=even.root;
          for(let m=1;m<=K;++m) {
            let c=flat[2*m];
            for(let j=1;j<=m;++j) c-=partial[5][2*j]*z[m-j];
            node=node.children.get(c);
            if(!node) break;
            z.push(c);
          }
          if(node) {found=true;++compatibleLifts;full+=node.multiplicity;}
        }
        return;
      }
      const k=weights[i], prev=partial[i], next=partial[i+1];
      for(const row of lists[i]) {
        next.fill(0);
        for(let j=0;j<row.length;++j)
          for(let d=k*j;d<=N;++d) next[d]+=row[j]*prev[d-k*j];
        choose(i+1);
      }
    }
    choose(0);
    if(found){++compatible;ids.push(projected);}
    ++projected;
    return false;
  }
  const result=projectedSearch(N,0,1,N,0,{onTerminal:terminal});
  if(!result.complete || !Number.isSafeInteger(full)) throw Error("incomplete count");
  return {N,projected,compatible,lifts,compatibleLifts,full,evenAssignments:even.assignments,
    evenVectors:even.vectors,ids};
}
if(require.main===module) {
  const result=checkpoint(Number(process.argv[2]||7));
  if(!process.argv.includes("--ids")) delete result.ids;
  console.log(JSON.stringify(result));
}
module.exports={checkpoint};

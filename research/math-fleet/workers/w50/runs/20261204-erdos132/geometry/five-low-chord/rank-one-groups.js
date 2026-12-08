'use strict';
function noncentralWord(M,w) {
 const a=[w>>12,(w>>9)&7,(w>>6)&7,(w>>3)&7,w&7],{mod,pins,det}=M,lines=[];
 for(let i=0;i<5;i++)for(let j=0;j<i;j++)if(a[i]===a[j])lines.push(pins[i].map((z,h)=>mod(z-pins[j][h])));
 return lines.every(v=>!det(v,lines[0]));
}
function exactRankOneGroups(K,M,R,probes) {
 const valid=new Set(probes.filter(q=>q.probe).map(q=>q.line)),list=[],universal=[],{zero,mul,sub}=K;
 function proportional(a,b){const j=b.findIndex(z=>!zero(z));return j>=0&&a.every((v,i)=>zero(sub(mul(v,b[j]),mul(a[j],b[i]))));}
 for(const [tag,words] of R.planes){if(!valid.has(tag))continue;const rows=[];
  for(const w of words){if(!noncentralWord(M,w))continue;const A=K.tables[0][w>>3],B=K.tables[1][(w>>6)*8+(w&7)];
   const az=A.every(zero),bz=B.every(zero);if(!az&&!bz&&!proportional(A,B))continue;
   const plane=az?B:A;if(plane.every(zero))throw Error('nonzero modular plane vanished');let q=rows.find(z=>proportional(z.plane,plane));
   if(!q){q={tag,plane,words:[]};rows.push(q);list.push(q);}q.words.push(w);
  }
 }
 for(const w of R.univ)if(noncentralWord(M,w))universal.push(w);
 return {list,universal};
}
module.exports={noncentralWord,exactRankOneGroups};

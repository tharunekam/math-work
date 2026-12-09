'use strict';
const {E6,matrix,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
const seq=n=>Array.from({length:n},(_,i)=>i),hash=a=>a.reduce((u,v)=>u*7+v,0);
function cubeSearch(data,word,stopAfter=Infinity){
 const R=resolver(data),memo=new Map(),A=matrix(word,7),all=seq(7),options=[],stats={choices:0,compatiblePairs:0,tripleCandidates:0,fullCubes:0,oldCovers:0},hits=new Map();
 function opts(raw){const tag=hash(raw);if(!memo.has(tag))memo.set(tag,R.extensions(raw));return memo.get(tag);}
 function matrixWord(matrix,ids){return E6.map(([i,j])=>matrix[ids[i]][ids[j]]);}
 for(const a of all){const S=all.filter(i=>i!==a),ext=opts(matrixWord(A,S));
  options[a]=ext.filter(row=>row.some((v,j)=>v!==A[a][S[j]])).map(row=>{const spoke=Array(7).fill(6);S.forEach((v,i)=>spoke[v]=row[i]);const same=S.filter(i=>spoke[i]===A[a][i]).reduce((m,i)=>m|(1<<i),0);return {spoke,same};});
 }
 function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
 const pairMemo=new Map();
 function pair(a,b,am,bm){const key=a+','+b+','+am+','+bm;if(pairMemo.has(key))return pairMemo.get(key);
  const a0=options[a][am],b0=options[b][bm];if(pop(a0.same&b0.same)>1){pairMemo.set(key,0);return 0;}
  const S=all.filter(i=>i!==a&&i!==b),raw=E6.map(([i,j])=>j===5?a0.spoke[S[i]]:A[S[i]][S[j]]),test=opts(raw);
  let bits=0;for(const v of test)if(S.every((k,i)=>b0.spoke[k]===v[i]))bits|=1<<v[5];pairMemo.set(key,bits);return bits;
 }
 function check(a,b,c,U,am,bm,cm,x,y,z){
  const aa=options[a][am].spoke,bb=options[b][bm].spoke,cc=options[c][cm].spoke,E=Array.from({length:10},()=>Array(10).fill(-1)),end=[a,b,c],vv=[aa,bb,cc];
  for(let i=0;i<7;i++)for(let j=0;j<7;j++)E[i][j]=A[i][j];
  for(let h=0;h<3;h++)for(let i=0;i<7;i++)E[7+h][i]=E[i][7+h]=i===end[h]?6:vv[h][i];
  E[7][8]=E[8][7]=x;E[7][9]=E[9][7]=y;E[8][9]=E[9][8]=z;
  const S=[...U,7,8],raw=matrixWord(E,S),want=[...U.map(k=>cc[k]),y,z];if(!opts(raw).some(w=>w.every((v,i)=>v===want[i])))return;
  stats.fullCubes++;const occ=Array(7).fill(0),deg=Array.from({length:10},()=>Array(7).fill(0)),out=[];
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++){const h=E[i][j];out.push(h);occ[h]++;deg[i][h]++;deg[j][h]++;}
  if(deg.some(v=>v.some(x=>x>=7)))return;
  for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)if(occ.some((h,k)=>h-deg[i][k]-deg[j][k]+(E[i][j]===k?1:0)===0))return;
  stats.oldCovers++;const key=canonicalMetric(out,10);if(!hits.has(key))hits.set(key,{key,representative:out.join(''),pair:[a,b,c]});
 }
 for(let a=0;a<7;a++)for(let b=a+1;b<7;b++)for(let c=b+1;c<7;c++){const U=all.filter(i=>![a,b,c].includes(i));
  for(let i=0;i<options[a].length;i++)for(let j=0;j<options[b].length;j++){stats.choices++;const x=pair(a,b,i,j);if(!x)continue;stats.compatiblePairs++;
   for(let k=0;k<options[c].length;k++){const y=pair(a,c,i,k),z=pair(b,c,j,k);if(!y||!z)continue;stats.tripleCandidates++;
    for(let m=x;m;m&=m-1)for(let n=y;n;n&=n-1)for(let h=z;h;h&=h-1){check(a,b,c,U,i,j,k,31-Math.clz32(m&-m),31-Math.clz32(n&-n),31-Math.clz32(h&-h));if(hits.size>=stopAfter)return {stats,partial:true,hits:[...hits.values()]};}
   }
  }
 }
 return {stats,options:options.map(v=>v.length),hits:[...hits.values()]};
}
module.exports={cubeSearch};

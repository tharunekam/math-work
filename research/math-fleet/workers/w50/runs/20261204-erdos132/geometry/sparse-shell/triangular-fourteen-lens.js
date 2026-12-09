/* Diameter-lens obstruction for the fourteen-point triangular-lattice classification.
   A triangular lattice with unit steps has squared norm x^2+xy+y^2. */
'use strict';
const norm=(x,y)=>x*x+x*y+y*y;
function grade(maxProgressions=1){
 const A=[0,0],B=[3,1],P=[A,B];
 for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
  const u=norm(x,y),v=norm(x-3,y-1);if(u>0&&u<=13&&v>0&&v<=13)P.push([x,y]);}
 const allowed=new Set([1,3,4,7,9,12,13]),N=P.length,D=P.map(([x,y])=>P.map(([u,v])=>norm(x-u,y-v))),hist={};
 const isAP=(a,b,c)=>[0,1].every(j=>P[a][j]+P[c][j]===2*P[b][j]),col=(a,b,c)=>(P[b][0]-P[a][0])*(P[c][1]-P[a][1])===(P[b][1]-P[a][1])*(P[c][0]-P[a][0]);
 let survive=0,max=0,explored=0;
 function dfs(S,k,ap){
  explored++;max=Math.max(max,S.length);hist[S.length]=(hist[S.length]||0)+1;if(S.length===14){survive++;return;}
  for(let v=k;v<N;v++){
   if(S.some(i=>!allowed.has(D[v][i])))continue;
   let q=ap,ok=true;for(let j=1;j<S.length&&ok;j++)for(let i=0;i<j&&ok;i++){
    const a=S[i],b=S[j];if(!col(a,b,v))continue;
    if(isAP(a,b,v)||isAP(a,v,b)||isAP(b,a,v))q++;if(q>maxProgressions){ok=false;break;}
    for(let h=0;h<i;h++)if(col(S[h],a,b)){ok=false;break;}
   }if(ok)dfs([...S,v],v+1,q);
  }
 }dfs([0,1],2,0);return {lens:N,max,explored,survive,hist};
}
module.exports={grade};if(require.main===module)console.log(JSON.stringify(grade(process.argv.includes('--without-progressions')?Infinity:1)));

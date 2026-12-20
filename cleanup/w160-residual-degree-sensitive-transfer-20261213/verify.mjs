// Exact catalogue replay. Usage: node verify.mjs ResidualPairs.lean graph-audit.json
import {readFileSync} from 'node:fs';
function check(src, graph){
 const assert=(x,msg)=>{if(!x)throw Error(msg)};
 const A=Array.from({length:16},()=>Array(16).fill(0n));for(const [i,j] of graph.edges){assert(i<j&&!A[i][j],"bad edge");A[i][j]=A[j][i]=1n;}
 const isEdge=(i,j)=>{if(i>j)return isEdge(j,i);if(j<8)return j-i>=3&&j-i<=5;if(i<8){let t=j-8;return ((t===0||t===3)&&i<3)||((t===4||t===1)&&i>=3&&i<6)||((t===2||t===5)&&i>=6)}let a=i-8,b=j-8;return (a<6&&b<6&&((a+1)%6===b||(b+1)%6===a))||(b===6&&[0,4,2].includes(a))||(b===7&&[3,1,5,6].includes(a));};
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)assert(Boolean(A[i][j])===isEdge(i,j),"graph mismatch");
 let triangles=0;for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)for(let k=j+1;k<16;k++)if(A[i][j]&&A[i][k]&&A[j][k])triangles++;
 assert(triangles===0,"triangle");
 const groups=[...src.matchAll(/private def group_(\d) : Array Pair := #\[\n([\s\S]*?)\n\]/g)];
 assert(groups.length===4,"group count");
 const rows=[];let min=null,degreeMin=null;
 const a=5n,b=487n;
 function profile(t){
  const degrees=A.map(row=>row.reduce((s,x,i)=>s+x*t[i],0n));
  const max=degrees.reduce((x,y)=>x>y?x:y);
  const min=degrees.filter((_,i)=>t[i]>0n).reduce((x,y)=>x<y?x:y);
  const score=degrees.reduce((s,x,i)=>s+x*t[i],0n);
  const alternate=graph.edges.reduce((s,[i,j])=>s+2n*t[i]*t[j],0n);
  assert(score===alternate,"ordered score");
  return {score,spread:max-min};
 }
 for(const [_,g,body] of groups){
  const entries=[...body.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)];
  assert(entries.length===131,"row count");
  for(const [line,n0,l,r] of entries){
   const n=BigInt(n0),u=l.split(",").map(x=>BigInt(x.trim())),v=r.split(",").map(x=>BigInt(x.trim()));
   assert(u.length===16&&v.length===16&&n>0n&&u.every(x=>x>=0n)&&v.every(x=>x>=0n),"data");
   assert(2n*u.reduce((s,x)=>s+x,0n)===n&&2n*v.reduce((s,x)=>s+x,0n)===n,"mass");
   const U=profile(u),V=profile(v),S=U.spread>V.spread?U.spread:V.spread,E=U.score+V.score;
   const slack=8n*n*n*b*b-100n*E*b*b-100n*S*n*a*b-25n*n*n*a*a;
   const degSlack=1943n*n*n-25600n*E;
   assert(slack>=0n&&degSlack>=0n,"radius");
   const row={index:rows.length,denominator:n.toString(),leftScore:U.score.toString(),rightScore:V.score.toString(),spread:S.toString(),radiusSlack:slack.toString(),radiusSlackDenominator:(100n*n*n*b*b).toString(),degreeSlack:degSlack.toString()};
   rows.push(row);
   if(!min||slack*BigInt(min.radiusSlackDenominator)<BigInt(min.radiusSlack)*BigInt(row.radiusSlackDenominator))min=row;
   if(!degreeMin||degSlack*BigInt(degreeMin.denominator)**2n<BigInt(degreeMin.degreeSlack)*n*n)degreeMin=row;
  }
 }
 assert(rows.length===524,"catalogue");
 return {pairs:rows.length,edges:graph.edges.length,triangles,uniformUnconditionalRadius:"5/487",uniformDegreeBoundRadius:"21/2048",minimumSlack:min,minimumOriginalEnergyMargin:degreeMin,rows};
}
const result=check(readFileSync(process.argv[2],'utf8'),JSON.parse(readFileSync(process.argv[3],'utf8')));
console.log(JSON.stringify(result,null,2));

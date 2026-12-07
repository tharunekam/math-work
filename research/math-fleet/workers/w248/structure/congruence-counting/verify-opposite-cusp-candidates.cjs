'use strict';
const {denseCongruenceClasses}=require('./positive-direction-integral-census.cjs');
const {smallK,shortPowerLift,checkWord}=require('./verify-principal-and-cusp-through-50.cjs');
function powerCensus(L,minN,dense){const powers=new Map();if(L%2)throw Error('even half radius');
 const scan=dense(L/2,minN,0,2**20,null,(n,sgn,a,b,c,d,len)=>{if(len>L)return;const h=Math.abs((b*c-a*d)%n),k=Math.min(h,n-h);
  if(k<=L)return;let M=powers.get(n);if(!M)powers.set(n,M=new Map());if(len<(M.get(k)??Infinity))M.set(k,len);
 });return {L,minN,stats:{rows:scan.primitiveRows,coordinates:scan.rowHeight,rowMatches:scan.rowMatches,matrixComparisons:scan.matrixComparisons},powers:[...powers].sort((a,b)=>a[0]-b[0]).map(([n,M])=>[n,[...M].sort((a,b)=>a[0]-b[0])])};
}

function oppositeStage(L,levels,start,end,smallK,shortPowerLift,checkWord){const rows=[];for(const [n,rs] of levels.slice(start,end)){let candidates=0,volume=0,short=0,maxWord=0,sumWord=0;const difficult=[],all=new Set(rs.map(r=>r[0]));for(let k=25;200*k<=93*n;k++){
 const contains=[-1,0,1].some(e=>{const d=(2*k+e)%n;return all.has(Math.min(d,n-d));});
 if(!contains)continue;candidates++;
 if(smallK(n,k).diameterTooLarge){volume++;continue;}
 const w=shortPowerLift(n,k,k);if(w){checkWord(n,k,w);short++;maxWord=Math.max(maxWord,w.length);sumWord+=w.length;}else difficult.push(k);
 }rows.push({n,candidates,volume,short,maxWord,sumWord,difficult});}return rows;}
function verify(L,start=0,end=Infinity){const q=powerCensus(L,1341,denseCongruenceClasses);return {L,stats:q.stats,rows:oppositeStage(L,q.powers,start,end,smallK,shortPowerLift,checkWord)};}
if(require.main===module){const [L,start,end]=process.argv.slice(2).map(Number);console.log(JSON.stringify(verify(L,start,end)));}
module.exports={powerCensus,oppositeStage,verify};

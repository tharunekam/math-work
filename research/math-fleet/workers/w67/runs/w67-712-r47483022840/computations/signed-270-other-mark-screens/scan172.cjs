const {enumerateProfiles,highMatrices,rowTable,localMatrix}=require('./inputs/high.cjs');
const {strongTable,canonicalHigh}=require('./strong172.cjs');
function trim172(L,eng){
 const O=eng.O.map((rs,i)=>rs.map((states,j)=>states.map((s,rawIndex)=>({...s,rawIndex})).filter(s=>{
   const E=270-L[i].p-L[j].p+s.c,H=19-L[i].h-L[j].h+s.h;
   return E!==172||H>=15;
 })));
 return {...eng,O};
}
function scan(root,P,L,eng,mark){
 const raw=rowTable(P,L,eng.O),plans=new Map,stats=[0,0,0],shell=[];
 highMatrices(P,L,eng.O,M=>{
  stats[0]++;if(!canonicalHigh(P,M))return;stats[1]++;
  if(!plans.has(M[0]))plans.set(M[0],strongTable(P,L,eng,M[0],mark.kept));
  if(localMatrix(P,L,M,plans.get(M[0]),true)!==0)return;
  stats[2]++;shell.push(M.slice());
 },Infinity,raw);return {stats,shell};
}
module.exports={trim172,scan};

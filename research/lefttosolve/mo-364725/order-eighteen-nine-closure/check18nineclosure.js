"use strict";
function check(){
 const I=[0,1,2,3], colors=[0,1,2], verts=[[1,2,3],[0,2,3],[0,1]];
 const pairs=a=>a.flatMap((v,i)=>a.slice(i+1).map(w=>[v,w].join(",")));
 const all=pairs(I), inside=verts.map(pairs), triples=I.map(i=>I.filter(j=>i!==j));
 let singletonProfiles=0, threeRowsSurvivors=0, fourPlusOneProfiles=0, fourPlusOneSurvivors=0;
 const details=[];
 for(const w of colors) for(const v of colors) if(w!==v) {
  const q=colors.find(x=>x!==w&&x!==v);
  for(const L of triples) {
   if(!L.every(i=>verts[w].includes(i))) continue;
   singletonProfiles++;
   const missing=pairs(L.filter(i=>!verts[v].includes(i)));
   if(missing.length>=2) threeRowsSurvivors++;
   const required=[...new Set([...inside[v],...inside[q]])];
   const absent=all.filter(p=>!required.includes(p));
   if(absent.length!==2) throw Error("two missing group edges not forced");
   const endpoints=absent.map(p=>p.split(",").map(Number).filter(i=>verts[2].includes(i)));
   if(endpoints.some(p=>p.length!==1)||endpoints[0][0]!==endpoints[1][0]) throw Error("missing edges do not share sole z endpoint");
   const danglingA=all.filter(p=>p.startsWith("0,")&&p!=="0,1").concat(["outside-I-a"]);
   const danglingB=all.filter(p=>p.split(",").includes("1")&&p!=="0,1").concat(["outside-I-b"]);
   for(const a of danglingA) for(const b of danglingB) {
    fourPlusOneProfiles++;
    if(absent.every(p=>p===a||p===b)) fourPlusOneSurvivors++;
   }
   details.push({w,v,q,L,missingExceptionalPairs:missing,missingGroupEdges:absent,soleZEndpoint:endpoints[0][0]});
  }
 }
 if(singletonProfiles!==4||threeRowsSurvivors||fourPlusOneSurvivors) throw Error("residual profile survived");
 return {singletonProfiles,threeRowsSurvivors,fourPlusOneProfiles,fourPlusOneSurvivors,details,scope:"normalized endpoint and dangling-slot implications conditional on coverage-nine reduction; not a full physical census"};
}
console.log(JSON.stringify(check(),null,2));

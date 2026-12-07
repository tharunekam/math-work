'use strict';
const {allLevelRanks}=require('./verify-all-level-ranks-25-27.cjs');
function congruenceClasses(K,minN,lo,hi){
 const classes=new Map(),lex=(a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]||a[3]-b[3];
 function onMatch(n,a,v){const mod=x=>(x%n+n)%n,pack=s=>((mod(s*a[0])*n+mod(s*a[1]))*n+mod(s*a[2]))*n+mod(s*a[3]);
   const key=Math.min(pack(1),pack(-1));if(!Number.isSafeInteger(key))throw Error('packing');
   let cl=classes.get(n);if(!cl){cl=new Map();classes.set(n,cl);}
   let members=cl.get(key);if(!members){members=new Map();cl.set(key,members);}
   members.set(a.slice(0,4).join(),a);members.set(v.slice(0,4).join(),v);
 }
 const q=allLevelRanks(K,minN,{onMatch,directionRange:[lo,hi]});
 const levels=[...classes].sort((a,b)=>a[0]-b[0]).map(([n,rows])=>[n,[...rows].sort((a,b)=>a[0]-b[0]).map(([id,v])=>[id,[...v.values()].sort(lex)])]);
 return {K,minN,lo,hi,projectiveHalfBall:q.projectiveHalfBall,primitiveRows:q.primitiveRows,rowHeight:q.rowHeight,rowMatches:q.rowMatches,matrixComparisons:q.matrixComparisons,levels};
}
module.exports={congruenceClasses};

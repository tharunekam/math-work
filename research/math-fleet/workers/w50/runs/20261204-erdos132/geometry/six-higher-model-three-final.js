'use strict';
const {int,frac,neg,plus,minus,times,radical}=require('./six-higher-model-nine-real-census.js');
const {ck,square}=require('./six-higher-model-one-real-intervals.js');
const {makeThreeCase}=require('./six-higher-model-three-real-intervals.js');
function gradeModelThreeFinal(supports,words,rows){if(supports.length!==81||words.length!==469||rows.length!==supports.length||rows.some((r,i)=>r.index!==i))throw Error('incomplete grade');let nonemptyWordMasks=0,totalPieces=0;const exceptions=[];
 for(const row of rows){const s=supports[row.index];nonemptyWordMasks+=row.masks.pieces.reduce((n,q)=>n+q.masks.length,0);for(const field of row.concurrent.pieces){totalPieces++;if(field.wild.length>=4)throw Error('generic observer remainder');if(!field.atoms.length)continue;
 if(s.poly.join()!=='5,3'||row.concurrent.scale!=='3'||field.f.join()!=='9,5,1'||s.realRoots.length!==1)throw Error('unexpected residual field');
 const T=s.realRoots[0].map(BigInt),co=frac(T,2n),si=radical(minus(int(1),square(co))),W=[ck(3,co),ck(3,si)],grade=makeThreeCase(T,words);
 for(const a of field.atoms){if(a.p.length!==2||a.p[0].length!==2||a.p[1].length!==1||BigInt(a.p[1][0])<=0n)throw Error('unexpected residual degree');const [b,c]=a.p[0].map(BigInt),d=BigInt(a.p[1][0]),v=[frac(neg(plus(int(b),times(int(c),W[0]))),d),frac(neg(times(int(c),W[1])),d)],out=grade(v,a.ids,true);
 if(out.upper>10)throw Error('large exceptional board remains');exceptions.push({support:row.index,definingVPolynomial:a.p,eligibleRecordIds:a.ids,compatibleRecordIds:out.kept,extraSiteUpperBound:out.upper,candidatePositions:out.positions?.length??null});}}}
 return {higherModel:3,angularSections:29,fullOldRowRecords:343,doubleFreshNoncentralAxisRecords:126,normalizedObserverRecords:469,algebraicSupports:supports.length,realStepTraces:supports.reduce((n,q)=>n+q.realRoots.length,0),fieldPieces:totalPieces,nonemptyObserverWordMasks:nonemptyWordMasks,exceptionalSupports:new Set(exceptions.map(q=>q.support)).size,exceptionalAtoms:exceptions,ordinaryExtraSiteBound:10};}
module.exports={gradeModelThreeFinal};
if(require.main===module){const supports=require('./six-higher-model-three-concurrent-steps.json'),rows=Array.from({length:27},(_,i)=>require('./six-higher-model-three-fields/supports-'+String(3*i).padStart(3,'0')+'.json')).flat(),words=Array.from({length:47},(_,i)=>require('./six-higher-model-three-step/records-'+String(10*i).padStart(3,'0')+'.json')).flat().map(q=>q.word);console.log(JSON.stringify(gradeModelThreeFinal(supports,words,rows)));}

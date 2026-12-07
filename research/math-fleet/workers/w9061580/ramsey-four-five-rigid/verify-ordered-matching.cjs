'use strict';
const base=require('./verify-minimum-deficit.cjs');
const matched=require('./verify-matched-edges.cjs');
const [A,B]=base.inputs(),D=base.catalogData(A,B),a=44;
const data=B.flatMap((g,b)=>D.tb[b]===19?[[b,base.prepare(A[a],g,D).rows[A[a].findIndex(m=>base.count(m)===1)].length]]:[]);
data.sort((x,y)=>x[1]-y[1]||x[0]-y[0]);
if(data.length!==344)throw Error('wrong number of nineteen-triangle types');
const first=Number(process.argv[2]??0),end=Number(process.argv[3]??344);
if(!Number.isInteger(first)||!Number.isInteger(end)||first<0||first>end||end>344)throw Error('use a half-open range of the 344 roots');
const tables=matched.matchingIndices(A,B,D,a);
for(let i=first;i<end;i++){
 const b=data[i][0],row=matched.runMatched(A,B,D,tables,a,b);
 console.log(JSON.stringify({order:i,...row}));
}

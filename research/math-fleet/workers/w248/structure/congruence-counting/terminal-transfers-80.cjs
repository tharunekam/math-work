'use strict';
const {enumerateCandidates}=require('./verify-terminal-through-32.cjs');
const {adjacentTransfer}=require('./fast-adjacent-split-transfer.cjs');
const {singleTransfer}=require('./fast-single-split-transfer.cjs');
function transfer(row){const {s,j,q,n,cap}=row;
 if(j+s/2>n)return {...row,capacityOnly:true};
 const A=enumerateCandidates(q,false,{closedMin:n,closedMax:n,slack:n-2*q+1,shapesOnly:true}).owned;
 if(!A.length)throw Error('missing target');
 return {...row,records:A.map(x=>(s===2?singleTransfer:adjacentTransfer)(x,j,cap))};
}
module.exports={transfer};
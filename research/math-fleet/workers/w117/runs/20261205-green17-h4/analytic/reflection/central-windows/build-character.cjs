'use strict';
const {runChosen,groupFormula}=require('./build-groups.cjs');
function parityGroup(rank,character){const size=(1<<rank)-1;return Array.from({length:139},(_,i)=>i).filter(i=>{let v=(1+i%size)&character,p=0;while(v){p^=1;v&=v-1}return p===1})}
if(require.main===module){
const [rank,character]=process.argv.slice(2,4).map(Number);if(rank<2||rank>7||character<=0||character>=2**rank)throw Error('invalid binary character');const ps=parityGroup(rank,character);
if(process.argv[4]==='cover')console.log(JSON.stringify(groupFormula(ps,false).best));
else runChosen('Rank'+rank+'G'+character,ps,Number(process.argv[4]),false,process.argv[5],Number(process.argv[6]||160000))}
module.exports={parityGroup};

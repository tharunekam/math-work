'use strict';
const fs=require('fs'),path=require('path');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
function check(patterns,solutions,start=0,end=patterns.length,colors=6){
 const rows=[];
 for(let i=start;i<end;i++)for(const [j,s] of (solutions[i].solutions||[]).entries()){
   if(!s.f||s.lengths.length!==colors)continue;
   const c=candidates(patterns[i],s);
   const inj=verifyFibers(patterns[i],s,c),hist=grade(c);
   rows.push({i,j,prime:c.p,root:c.z,sites:c.nonpins.length,inj,hist});
 }
 return rows;
}
module.exports={check};
if(require.main===module){
 const base=process.argv[2];
 if(!base)throw Error('Pass the seven-distances directory from the pinned upstream catalogue.');
 const patterns=JSON.parse(fs.readFileSync(path.join(base,'certificates/L8.json'))).patterns;
 const solutions=JSON.parse(fs.readFileSync(path.join(base,'fourteen/solutions8.json'))).by_pattern;
 console.log(JSON.stringify(check(patterns,solutions,Number(process.argv[3]||0),Number(process.argv[4]||patterns.length),Number(process.argv[5]||6)),null,1));
}

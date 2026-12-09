'use strict';
const fs=require('fs'),path=require('path');
const {candidates,grade}=require('./modular-observers.js');
const {verifyFibers}=require('./fiber-identities.js');
const base=process.argv[2];
if(!base)throw Error('Pass the seven-distances directory from the pinned upstream catalogue.');
const patterns=JSON.parse(fs.readFileSync(path.join(base,'data/L10.json'))).patterns;
const solutions=JSON.parse(fs.readFileSync(path.join(base,'data/solutions.json')));
const rows=[];
for(let i=0;i<solutions.length;i++)for(let j=0;j<solutions[i].length;j++){
 const s=solutions[i][j];if(!s.f)continue;
 const c=candidates(patterns[i],s);
 const injectivity=verifyFibers(patterns[i],s,c),hist=grade(c);
 rows.push({i,j,degree:s.f.length-1,prime:c.p,root:c.z,basis:c.basis,candidates:c.nonpins.length,
            maxOrder:Math.max(...Object.keys(hist).map(Number)),injectivity,hist});
}
if(rows.length!==30||rows.some(r=>r.maxOrder>19||(r.hist[19]&&r.hist[19].minRare<8)))throw Error('failed cutoff');
console.log(JSON.stringify(rows,null,1));

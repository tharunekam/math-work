'use strict';
const fs=require('fs'),path=require('path');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../ten-core-nine/fields/fiber-identities.js');
const {orbitGrade}=require('./nonagon-orbits.js');
const base=process.argv[2],pa=JSON.parse(fs.readFileSync(path.join(base,'certificates/L9.json'))).patterns;
const ss=JSON.parse(fs.readFileSync(path.join(base,'fifteen/solutions9.json'))).by_pattern;
const finite=[],permutation=[3,5,6,4,1,8,7,0,2];
const D=Array.from({length:9},()=>Array(9).fill(-1));let pos=0;
for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)D[i][j]=D[j][i]=pa[97][pos++];
for(let i=0;i<9;i++)for(let j=0;j<9;j++)if(D[i][j]!==D[permutation[i]][permutation[j]])throw Error('nonagon isometry');
let u=0;const cycle=new Set();while(!cycle.has(u)){cycle.add(u);u=permutation[u];}if(u||cycle.size!==9)throw Error('not a nine-cycle');
let orbit;
for(const i of [97,123]){
 const rec=ss[i].solutions[0],c=candidates(pa[i],rec),injectivity=verifyFibers(pa[i],rec,c),hist=grade(c);
 if(i===97){if(c.freeAxes.length!==9)throw Error('nonagon axes');orbit=orbitGrade(c);}
 if(i===123&&c.freeAxes.length)throw Error('unexpected free bisector');
 finite.push({i,j:0,prime:c.p,root:c.z,basis:c.basis,candidates:c.nonpins.length,freeAxes:c.freeAxes,injectivity,hist});
}
if(orbit.maxCardinalityUpperBound!==19||orbit.minRare19!==8||orbit.exceptional.length)throw Error('nonagon outcome');
console.log(JSON.stringify({finite,orbit},null,1));

'use strict';
const fs=require('fs'),path=require('path');
const {candidates,grade}=require('../../ten-core-nine/fields/modular-observers.js');
const {verifyFibers,exactShape}=require('../../ten-core-nine/fields/fiber-identities.js');
const {gradeAxes}=require('./paired-axis.js');
const {possibleAxes,testBoard}=require('./partial-axis.js');
const {exactAxes,verifyCollapsed}=require('./partial-axis-identities.js');
const {pureParameters}=require('./partial-axis-only.js');
const root=process.argv[2],P=JSON.parse(fs.readFileSync(path.join(root,'certificates/L8.json'))).patterns;
const S=JSON.parse(fs.readFileSync(path.join(root,'fourteen/solutions8.json'))).by_pattern;
const calibrated=[],paired=[],axisBoards=[],exact=[],pure=[];
for(let i=0;i<P.length;i++)for(let [j,rec] of(S[i].solutions||[]).entries()){
 if(!rec.f||rec.lengths.length>5)continue;
 const c=candidates(P[i],rec),hist=grade(c),injectivity=verifyFibers(P[i],rec,c);
 calibrated.push({i,j,colors:rec.lengths.length,candidates:c.nonpins.length,axes:c.freeAxes.map(a=>a.edges.length),injectivity,
   maxOrder:Math.max(...Object.keys(hist).map(Number)),large:Object.fromEntries(Object.entries(hist).filter(([n])=>Number(n)>=19))});
 if(!c.freeAxes.length)continue;
 if(rec.lengths.length===5){paired.push({i,...gradeAxes(c)});continue;}
 const data=possibleAxes(c),paramRows=data.axes.map(a=>data.parameters(a)),out=[];
 exact.push([i,verifyCollapsed(verifyFibers,P[i],rec,c,data,paramRows)]);
 for(let h=0;h<data.axes.length;h++){
   const by=[],fail=[];
   for(const p of paramRows[h].values()){const z=testBoard(c,h,data,p);if(!z.collapsed){by.push(z);if(Object.keys(z.large).length)fail.push([p.r,z.large]);}}
   out.push({n:by.length,max:Math.max(...by.map(b=>b.maximum)),fail});
 }axisBoards.push([i,out]);
 if([555,563,692].includes(i)){
   const shape=exactShape(P[i],rec,c.basis),{T,checked,sameRadiusCap}=pureParameters(i,shape,c,data,exactAxes);
   const t=T.flatMap((row,h)=>[...row.values()].map(p=>testBoard(c,h,data,p,false)));
   pure.push({id:i,checked,sameRadiusCap,count:T.map(x=>x.size),max:t.length?Math.max(...t.map(a=>a.maximum)):0,large:t.flatMap(a=>Object.entries(a.large))});
 }else if(c.freeAxes.length>5||c.freeAxes.some(a=>a.edges.length!==3))throw Error('pure axis count');
}
for(const [file,value] of [['calibrated-field-grades.json',calibrated],['free-five-color.json',paired],['free-four-color.json',{calibrated:axisBoards,exact,pure}]]){
 const old=JSON.parse(fs.readFileSync(path.join(__dirname,file)));
 if(JSON.stringify(old)!==JSON.stringify(value))throw Error('replay changed for '+file);
}
console.log('PASS: 37 eight-pin nonrational records with four or five old lengths');

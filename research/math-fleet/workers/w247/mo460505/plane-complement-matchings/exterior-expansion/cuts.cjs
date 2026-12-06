#!/usr/bin/env node
'use strict';
const {models} = require('../models-and-word.json');
const profiles = new Map();
let total=0, maxMixed=[0,1], maxRed=[0,1];
for(const rows of models) {
  const t=Array.from({length:13},(_,a)=>Array.from({length:13},(_,b)=>a===b?a:-1));
  for(const line of rows)for(const a of line)for(const b of line)if(a!==b)t[a][b]=line.find(x=>x!==a&&x!==b);
  for(const L of rows){
    const side=Array.from({length:13},(_,a)=>a).filter(a=>!L.includes(a)),edges=[];
    for(const a of L)for(let i=0;i<10;i++)if(side[i]<t[a][side[i]])edges.push([i,side.indexOf(t[a][side[i]])]);
    const outside=rows.filter(line=>line.every(a=>!L.includes(a))).map(line=>line.map(a=>side.indexOf(a)));
    if(edges.length!==15||outside.length!==10)throw Error('pencil counts');
    for(let mask=1;mask<1023;mask++){
      const bit=i=>(mask>>i)&1;
      const n=side.reduce((k,_,i)=>k+bit(i),0),cut=edges.filter(([i,j])=>bit(i)!==bit(j)).length,counts=[0,0,0,0];
      for(const [i,j,k]of outside)counts[bit(i)+bit(j)+bit(k)]++;
      const [f0,f1,f2,f3]=counts, mixed=f1+f2, red=f1+2*f2;
      if(cut===0||mixed>3*cut||red>6*cut||3*f3+red!==3*n)throw Error('local inequality');
      if(mixed*maxMixed[1]>maxMixed[0]*cut)maxMixed=[mixed,cut];
      if(red*maxRed[1]>maxRed[0]*cut)maxRed=[red,cut];
      const profile=[n,cut,f0,f1,f2,f3],key=profile.join(',');
      if(!profiles.has(key))profiles.set(key,{profile,count:0});
      profiles.get(key).count++;total++;
    }
  }
}
const lower=[];
for(let s=1;s<=60;s++){
  let c=s%2;
  while(19*c<s*(53-s)||10*c<s*(120-s)-2680||c<13*s-s*(s-1))c+=2;
  if(c<s)throw Error('global bound');
  lower.push([s,c]);
}
console.log(JSON.stringify({pointedPlanes:52,testedCuts:total,distinctProfiles:profiles.size,
  maxMixedOverCut:maxMixed,maxMixedRedIncidencesOverCut:maxRed,profileColumns:['red','matchingCrossings','allBlue','oneRed','twoRed','allRed'],
  profiles:[...profiles.values()].sort((a,b)=>{for(let i=0;i<6;i++)if(a.profile[i]!==b.profile[i])return a.profile[i]-b.profile[i];return 0;}),
  globalLowerBounds:lower},null,2));

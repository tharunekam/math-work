"use strict";
const fs=require('node:fs'),assert=require('node:assert/strict');
function edit(name,changes){let s=fs.readFileSync(name,'utf8');for(const [a,b]of changes){assert(s.includes(a),'missing '+name+' hook '+a);s=s.replaceAll(a,b);}fs.writeFileSync(name,s);}
edit('setup-domain.js',[['prep(55,57)','prep(54,54)'],['generate(55,57,inp)','generate(54,54,inp)']]);
edit('static55.js',[['raw=data(55,57),v=build(55,57,inp,raw)','raw=data(54,54),v=build(54,54,inp,raw)']]);
edit('common-proposals55.js',[['[55,56,57]','[54]']]);
edit('check-overlay-domain.js',[['55,57','54,54'],['[55,56,57]','[54]'],['31138,31144','31144,31146'],['6534,6537','6536,6537'],['6195000000000','6311000000000'],['177000000000','183000000000'],['[473,495,684,854]','[471,495,684,879]']]);
edit('coupled-energy-handoff.js',[['55-56','54-54']]);edit('build-block-capacity-join.js',[['[55,56]','[54]']]);
const denses=[0,10,20,30,40,50,60,70,80,100,120,150,180,210,240,270,300,...Array.from({length:350},(_,i)=>301+i),660,680,700,710,720,730,740,750,760,770,780,790,800,810,820,830,840,850,860,900,950,1000,1200,1500,2000];
for(const [name,variable] of [['lattice-small-high','zlo'],['lattice-small-low','targets']]){
 const s=fs.readFileSync(name+'.js','utf8'),re=new RegExp(variable+'=\\[[^\\]]+\\]');assert(re.test(s),'variance grid missing');
 fs.writeFileSync('dense-'+name+'.js',s.replace(re,variable+'='+JSON.stringify(denses)));
}

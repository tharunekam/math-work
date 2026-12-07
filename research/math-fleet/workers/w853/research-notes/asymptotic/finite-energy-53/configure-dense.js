const fs=require("fs"),assert=require("assert");
const denses=[0,10,20,30,40,50,60,70,80,100,120,150,180,210,240,270,300,...Array.from({length:350},(_,i)=>301+i),660,680,700,710,720,730,740,750,760,770,780,790,800,810,820,830,840,850,860,900,950,1000,1200,1500,2000];
for(const [name,variable] of [['lattice-small-high','zlo'],['lattice-small-low','targets']]){
 const s=fs.readFileSync(name+'.js','utf8'),re=new RegExp(variable+'=\\[[^\\]]+\\]');assert(re.test(s),'variance grid missing');
 fs.writeFileSync('dense-'+name+'.js',s.replace(re,variable+'='+JSON.stringify(denses)));
}

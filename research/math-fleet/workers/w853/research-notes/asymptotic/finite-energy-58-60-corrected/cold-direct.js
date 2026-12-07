"use strict";
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict'),{createRequire}=require('node:module');
const base=process.cwd(),get=createRequire(path.join(base,'replay-entry.js')),api=get('./corrected-lattice'),expected=get('./expected-groups.json'),shape=get('./interpolation-shape'),profile=get('./natural-profile/profile.json');
const n=Number(process.argv[2]),low=Number(process.argv[3]),high=Number(process.argv[4]),sources={};
function medium(pool,mode){
 const k=pool+':'+mode;if(sources[k])return sources[k];
 if(mode==='basic')return sources[k]=get('./medium-'+pool);
 let v={'medium-primitive-54.js':fs.readFileSync(path.join(base,'medium-'+pool+'.js'),'utf8')};
 for(const m of ['./signed-quintic','./joint-exp-shift'])v=get(m).adapt(v);
 const raw=v['medium-primitive-54.js'],M={exports:{}};
 new Function('module','require','process','console','__dirname','__filename',raw)(M,get,process,console,base,path.join(base,'medium-'+pool+'.js'));
 return sources[k]=M.exports;
}
const groups=api.sections(n),result=[];assert.equal(groups[0][0],low);assert.equal(groups.at(-1)[1],high);
for(const [a,b,mode] of groups){
 const h=shape.verify(profile,n,Math.ceil(1000*b/(n*n)));
 const v=api.verifyGroup(n,a,b,mode,p=>get(p.startsWith('.')?p:'./'+p),medium,h);
 assert.deepEqual({mode,...v},expected[n].find(x=>x.low===a));result.push(...v.proven);
}
console.log(JSON.stringify({n,low,high,unit:10000000,proven:result}));

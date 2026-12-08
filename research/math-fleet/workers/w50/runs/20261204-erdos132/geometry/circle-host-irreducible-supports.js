'use strict';
const fs=require('fs'),path=require('path'),{isolates}=require('./six-higher-model-nine-real-census.js');
function bind(rows){const by=new Map(),trouble=[];
 for(const v of rows){if(v.wild)trouble.push(v.id);for(const p of v.polys){const key=p.join(',');if(!by.has(key))by.set(key,{poly:p,recordIds:[]});by.get(key).recordIds.push(v.id);}}
 const supports=[];for(const f of by.values()){const realRoots=isolates(f.poly.map(BigInt)).map(q=>q.map(String));if(realRoots.length)supports.push({...f,realRoots});}
 return {rawRecords:rows.length,rawProjectionPolynomials:rows.reduce((n,r)=>n+r.polys.length,0),coprimeParts:by.size,wildRecords:trouble,supports};
}
module.exports={bind};
if(require.main===module){const [dir,expression,output]=process.argv.slice(2),re=new RegExp(expression),files=fs.readdirSync(dir).filter(t=>re.test(t)).sort(),rows=files.flatMap(t=>JSON.parse(fs.readFileSync(path.join(dir,t))));const out=bind(rows);fs.writeFileSync(output,JSON.stringify(out));console.log(out.rawRecords,out.coprimeParts,out.wildRecords,out.supports.length,out.supports.reduce((n,h)=>n+h.realRoots.length*h.recordIds.length,0));}

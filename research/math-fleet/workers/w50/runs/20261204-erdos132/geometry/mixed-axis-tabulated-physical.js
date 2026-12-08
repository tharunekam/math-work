'use strict';
const fs=require('fs'),path=require('path'),old=require('./five-circular-eight-three-mixed-axis-physical.js');
function bank(){
 const b=old.bank(),rows=JSON.parse(fs.readFileSync(path.join(__dirname,'five-circular-eight-three-mixed-axis','physical-norms.json'))),cache=new Map();
 if(rows.length!==b.B.records.length)throw Error('missing mixed-axis norm rows');
 return {B:b.B,norm(id){if(!cache.has(id))cache.set(id,rows[id].map(p=>p.map(BigInt)));return cache.get(id);}};
}
module.exports={...old,bank};

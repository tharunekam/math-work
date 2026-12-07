'use strict';
const fs=require('node:fs'),path=require('node:path'),math=require('./base/exact'),end=require('./base/tail'),ang=require('./base/angular/angular-100.cjs'),{inverseMajorant}=require('./inverse-majorant');
const read=k=>JSON.parse(fs.readFileSync(path.join(__dirname,k),'utf8'));
const samples=read('base/finite/samples.json'),caps=ang.verify(49,49).degreeTables[0].squaredMillionths,Q=10n**12n;
const p=end.capacityRatio(...samples),base=read('base/summary.json');
for(const [num,den,file] of [[1,1,'a-equal-nu.json'],[3,4,'a-three-fourths.json']]){
 const {A,J,diagnostic}=inverseMajorant(samples[1],num,den),degreeBounds=math.degreeBounds(A,J,15),r=end.tail(samples[1],degreeBounds,caps);
 const got={num,den,diagnostic,degreeBounds,...r,rawLower:String(p*BigInt(r.signedLower)/Q)};
 if(JSON.stringify(got)!==JSON.stringify(read(file))||BigInt(got.rawLower)<=BigInt(base.comparisonLower))throw Error('endpoint comparison');
 console.log(JSON.stringify({num,den,diagnostic,rawLower:got.rawLower}));}

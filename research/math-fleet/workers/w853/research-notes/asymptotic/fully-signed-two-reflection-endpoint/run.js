'use strict';
require('./finite/run');
const fs=require('node:fs'),path=require('node:path'),math=require('./exact'),end=require('./tail'),angular=require('./angular/angular-100.cjs'),physical=require('./path-distance-transfer');
const json=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),'utf8'));
const samples=json('finite/samples.json'),Q=10n**12n,n=49n,goals=json('summary.json');
const independent=require('./crosscheck').run(math);
const actual=[];
for(const ex of samples){const {A,J}=math.rationalMajorant(ex);actual.push(math.degreeBounds(A,J,15));}
for(let i=0;i<2;i++)if(JSON.stringify(actual[i])!==JSON.stringify(json((i?'swap':'natural')+'/table.json').k1through15UpperTrillionths))throw Error('marked table '+i);
const angularCaps=angular.verify(49,49).degreeTables[0].squaredMillionths,signed=end.tail(samples[1],actual[1],angularCaps),cap=end.capacityRatio(...samples),p=physical.permanent(49);
const prod=samples[0].scale.reduce((a,x)=>a*BigInt(x)**2n,1n),fact=Array.from({length:49},(_,i)=>BigInt(i+1)).reduce((a,b)=>a*b,1n),den=fact*(n*Q**3n)**n;
const upper=(Q*p*prod*(Q+20n)**n+den-1n)/den,lower=BigInt(signed.signedLower)*cap/Q;
const got={naturalP:p.toString(),naturalUpper:upper.toString(),signedStochasticLower:signed.signedLower,scaleRatioLower:cap.toString(),comparisonLower:lower.toString(),signedDetail:signed.detail};
if(JSON.stringify(got)!==JSON.stringify(goals)||lower<=upper)throw Error('endpoint inequality');
console.log(JSON.stringify({independent,...got}));
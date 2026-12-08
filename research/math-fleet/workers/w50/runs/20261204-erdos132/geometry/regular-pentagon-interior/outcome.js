'use strict';
const assert=require('node:assert/strict'),{pentagonGeneric}=require('./generic.js'),saved=require('./generic-receipt.json');
const result=pentagonGeneric();assert.deepEqual(result,saved);
const cyc=[[1n,0n,0n,0n],[0n,1n,0n,0n],[0n,0n,1n,0n],[0n,0n,0n,1n],[-1n,-1n,-1n,-1n]],zero=[0n,0n,0n,0n],expected=[];
for(let kind=0;kind<3;kind++)for(let j=0;j<5;j++){
 const X=[0,1,2][kind],Y=[0,2,1][kind],r=[];
 for(let h=0;h<4;h++){r.push((h===X?cyc[j]:zero).join(',')+'/1');r.push((h===Y?cyc[(5-j)%5]:zero).join(',')+'/1');}expected.push(r.join(';'));
}
assert.deepEqual([...expected].sort(),result.formulas);console.log(JSON.stringify({descriptions:result.descriptions,survivingDescriptions:result.survivingDescriptions,regularPins:5,dihedralObserverImages:10}));

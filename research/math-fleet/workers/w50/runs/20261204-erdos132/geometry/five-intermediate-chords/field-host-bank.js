'use strict';
const {cyclicPinField}=require('./cyclic-field.js'),{lowChordBank}=require('../five-low-chord/low-bank.js'),{integerPolynomials}=require('../verify_eight_seven_chords.js'),{realAlgebraicBoxes}=require('../two_triangle_real_algebraic.js'),{lowChordIntervalGraph}=require('../five-low-chord/low-bank-graph.js'),{gradeLowSeed}=require('../five-low-chord/low-seed-grade.js');
function fieldHostBank(K,pins,radius,metric){
 const {add,sub,mul,zero}=K,N=q=>add(mul(q[0],q[0]),mul(metric,mul(q[1],q[1]))),old=[];
 for(let i=0;i<5;i++){if(!zero(sub(N(pins[i]),radius)))throw Error('incorrect radius');for(let j=0;j<i;j++){const h=N(pins[i].map((v,k)=>sub(v,pins[j][k])));if(zero(h))throw Error('duplicate pin');if(!old.some(v=>zero(sub(v,h))))old.push(h);}}
 if(old.length!==6)throw Error('expected six old labels');
 const G={...K,old,pins,radiusSq:radius,k:metric},B=lowChordBank(0,0,G,integerPolynomials,realAlgebraicBoxes),sites=B.sites.filter((q,i)=>i<5||q.fresh<=2);
 return {minimal:G.minimal.map(String),metric:metric.map(String),radiusSquared:radius.map(String),pins:pins.map(q=>q.map(v=>v.map(String))),old:old.map(v=>v.map(String)),calibrated:sites.length,...gradeLowSeed(B,sites.map(q=>q.iv),5,lowChordIntervalGraph)};
}
function square345(){const K=cyclicPinField(6,[0,1,2,3,4]),pins=[[5,0],[-5,0],[0,5],[0,-5],[3,4]].map(q=>q.map(K.C));return fieldHostBank(K,pins,K.C(25),K.I);}
module.exports={fieldHostBank,square345};
if(require.main===module)console.log(JSON.stringify(square345()));

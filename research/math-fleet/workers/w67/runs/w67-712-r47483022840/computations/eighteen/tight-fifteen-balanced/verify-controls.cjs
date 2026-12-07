'use strict';
const fs=require('node:fs'),path=require('node:path'),get=x=>fs.readFileSync(path.join(__dirname,x),'utf8');
const engine=new Function(get('independent.js')+';return {model,prepareLift,lift,ordinaryWord,independentOne}')();
const records=[];for(let d=0;d<8;d++){const R=Array.from({length:5},(_,i)=>(1<<((i+1)%5))|(((d>>i)&1)?1<<((i+2)%5):0)),word=engine.ordinaryWord(5,R,[]),M=engine.prepareLift(engine.model(5,word));
 M.maxOut=5;M.requirements=[[2,1,-100],[1,0,-100]];
 for(const delta of [4,6,8])for(const extra of [0,1,2]){const E=M.T.length+delta,st={degreeChoices:0,legal:0};engine.lift(M,R,0,st,()=>{},E,extra,-100);const x=engine.independentOne(word,R,0,E,extra,-100,-100,-100,5);if(x.legal!==st.legal)throw Error('different candidate sets');records.push({d,delta,extra,legal:x.legal});}}
if(JSON.stringify(records)!==JSON.stringify(JSON.parse(get('small-controls.json'))))throw Error('regression receipt changed');console.log(JSON.stringify({cases:records.length,positive:records.filter(x=>x.legal>0).length,legal:records.reduce((s,x)=>s+x.legal,0)}));
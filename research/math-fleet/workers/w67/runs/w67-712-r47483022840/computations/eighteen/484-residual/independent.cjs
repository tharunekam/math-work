'use strict';
const {readFileSync} = require('node:fs');
const [geometry, path] = process.argv.slice(2);
const {computations18,patterns18}=require(geometry);
const C=computations18(),P=patterns18(), words=readFileSync(path,'ascii').trim().split('\n');
let n109=0,n110=0,nodes109=0,nodes110=0;
for(const word of words){
    const model = C.make(word,18);
    const options=P.sets(model),u=P.arcSearch(options,110),v=P.arcSearch(options,109);
    n109+=v.yes;n110+=u.yes;nodes109+=v.nodes;nodes110+=u.nodes;
}
if(words.length!==9171||n109!==53||n110!==0)throw Error('unexpected classification');
console.log(JSON.stringify({models:words.length,n109,n110,nodes109,nodes110}));

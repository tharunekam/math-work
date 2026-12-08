'use strict';
const fs=require('node:fs'),path=require('node:path');
const {supports}=require('./five-height-norms.js'),{grade}=require('./five-height-words.js');
if(require.main===module){
 const target=process.argv[2]||'.';fs.mkdirSync(target,{recursive:true});
 for(const h of [0,1])fs.writeFileSync(path.join(target,'source'+h+'.json'),JSON.stringify([...supports(h).polynomials,...grade(h).supports.map(w=>w.p)]));
}

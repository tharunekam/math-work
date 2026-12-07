'use strict';
const[a,b,d,k,depth]=process.argv.slice(2,7).map(Number),start=JSON.parse(process.argv[7]);const result=require('./sector')(require('./engine/generate')(),d,k,a,b,depth,start);console.log(JSON.stringify(result));

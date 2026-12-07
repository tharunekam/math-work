'use strict';
const x=process.argv.slice(2).map(Number);if(x.length!==5)throw Error('provide a,b,d,start,end');console.log(JSON.stringify(require('./batch')(31,...x,require('./configs'),require('./triple'))));

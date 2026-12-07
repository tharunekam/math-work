'use strict';
const {solve,signedState,candidates} = require('./moving_signed_deadline_search.js');
const base=[0,3,8,26,43,107,161];
const price=[9262,9261];
function options(prefix) {
  const values=[];
  candidates(signedState(prefix),prefix.at(-1)+1,(prefix.length+1)**3,x=>values.push(x));
  return values;
}
function checkChild(eighth,ninth) {
  if(!options(base).includes(eighth)) throw Error('inadmissible eighth coordinate');
  const selected=[...base,eighth];
  if(!options(selected).includes(ninth)) throw Error('inadmissible ninth coordinate');
  return solve([...selected,ninth],price,21);
}
if(require.main===module) {
  const eighth=Number(process.argv[2]);
  if(!Number.isSafeInteger(eighth)) throw Error('Usage: node unit21_seven_site_frontiers.cjs EIGHTH [NINTH]');
  if(!options(base).includes(eighth)) throw Error('inadmissible eighth coordinate');
  const prefix=[...base,eighth], ninths=options(prefix);
  if(process.argv[3]===undefined) {
    const roots=ninths.map(x=>checkChild(eighth,x));
    console.log(JSON.stringify({prefix,price,ninths,roots},null,2));
  } else console.log(JSON.stringify(checkChild(eighth,Number(process.argv[3])),null,2));
}
module.exports={base,price,options,checkChild};

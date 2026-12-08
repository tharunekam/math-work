'use strict';
const fs=require('node:fs'), path=require('node:path');
const inputs={...require('./stock/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(__dirname,'stock/energy-dual-check.js'),'utf8')};
const stock=require('./stock/loader')(inputs);
const packets=Object.fromEntries(['cycle','reverse','swap12','swap23'].map(id=>[id,require('./'+id+'/reference.json')]));
const planes=require('./planes.cjs').makePlanes(stock,packets);
function generate(root){
  if(!Array.isArray(root)||root.length<2||new Set(root).size!==root.length||root.some(d=>!Number.isInteger(d)||d<1||d>=30))throw Error('invalid fixed prefix');
  return require('./cover.cjs').cover(stock,stock.get('./energy-dual-check'),require('./stock/energy-dual').assign,
    require('./stock/fit-price.cjs').fitAndCertify,planes,packets,root,16);
}
module.exports={generate};
if(require.main===module)process.stdout.write(JSON.stringify(generate(JSON.parse(process.argv[2])))+'\n');

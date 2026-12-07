'use strict';
const fs=require('node:fs'),path=require('node:path');
const read=x=>fs.readFileSync(path.join(__dirname,x),'utf8');
const sources={...JSON.parse(read('tooling/stock-inputs.json')),'energy-dual-check.js':read('tooling/energy-dual-check.js')};
const loader=require('./tooling/loader'), assignment=require('./tooling/energy-dual'), fit=require('./tooling/fit-price.cjs').fitAndCertify;
const models=[require('./references/swap12.json'),require('./references/swap23.json'),require('./cycle/result.json').reference];
function configure(stock){const refs=require('./references/gibbs')(stock,models,assignment.energyDual);return require('./kernel')(stock,fit,assignment.assign,require('./prior.json'),refs);}
const original=configure(loader(sources)),fast=configure(loader({...sources,'four-block-certificate.js':read('fast.js')}));
const factorial=n=>{let x=1n;for(let i=2;i<=n;i++)x*=BigInt(i);return x;};
function audit(packet){const leaf=new Map(),branch=new Set();let strict=0n,equal=0n,open=0n,visited=0;
 function put(p,item){if(leaf.has(p.join()))throw Error('duplicate');leaf.set(p.join(),item);for(let k=packet.pair.length;k<p.length;k++)branch.add(p.slice(0,k).join());}
 for(const a of packet.leaves)put(a.prefix,a);for(const p of packet.open)put(p,null);
 function walk(p){const key=p.join();if(leaf.has(key)){visited++;const z=leaf.get(key);
 if(z){const r=original.verify({pair:p,leaves:[z],open:[]});strict+=BigInt(r.strict);equal+=BigInt(r.equal);}
 else open+=factorial(30-p.length);return;}if(!branch.has(key))throw Error('missing branch '+key);for(let d=1;d<=30;d++)if(!p.includes(d))walk([...p,d]);}walk(packet.pair);
 if(visited!==leaf.size||strict+equal+open!==factorial(30-packet.pair.length))throw Error('incomplete cover');
 return {prefix:packet.pair,closedLeaves:packet.leaves.length,openLeaves:packet.open.length,strict:String(strict),equal:String(equal),open:String(open)};
}
if(require.main===module){const [mode,arg,limitString,out]=process.argv.slice(2);if(mode==='verify'){const data=JSON.parse(fs.readFileSync(arg,'utf8'));const result=audit(data.packet);if(JSON.stringify(result)!==JSON.stringify(data.receipt))throw Error('receipt mismatches stock');console.log(JSON.stringify(result));}
 else if(mode==='make'){const p=JSON.parse(arg),depth=Number(limitString);if(!Array.isArray(p)||p.length<2||p.length>30||new Set(p).size!==p.length||p.some(x=>!Number.isInteger(x)||x<1||x>30)||!Number.isInteger(depth)||depth<p.length||depth>30||!out)throw Error('invalid arguments');
 const packet=fast.make(p,depth),receipt=audit(packet);fs.writeFileSync(out+'.tmp',JSON.stringify({packet,receipt}));fs.renameSync(out+'.tmp',out);console.log(JSON.stringify(receipt));}
 else throw Error('make PREFIX DEPTH OUT.json or verify OUT.json');}
module.exports={audit};
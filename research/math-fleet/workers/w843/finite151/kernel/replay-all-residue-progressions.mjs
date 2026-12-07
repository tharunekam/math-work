function strictCase(input){
  const primes=Array.from({length:150},(_,j)=>j+2).filter(p=>{for(let k=2;k*k<=p;k++)if(p%k===0)return false;return true});
  if(input.cutoff!==151||input.length!==450||input.profile.length!==5)throw Error('wrong endpoint');
  let leaves=0,splits=0,least=null,sites=0,maximum=0;
  function visit(node,r){
    const index=r.length;
    if('children' in node){
      const p=primes[index];
      if(node.prime!==p||node.children.length!==p)throw Error('missing residue');
      splits++;
      node.children.forEach((child,z)=>visit(child,[...r,z]));return;
    }
    if(!Array.isArray(node.sites)||!node.sites.length)throw Error('empty weight certificate');
    const table=new Map();
    for(const [n,a]of node.sites){
      if(!Number.isSafeInteger(n)||!Number.isSafeInteger(a)||n<1||n>450||a<=0||table.has(n)||r.some((z,i)=>n%primes[i]===z))throw Error('invalid support');
      table.set(n,BigInt(a));maximum=Math.max(maximum,a)
    }
    let total=[...table.values()].reduce((a,b)=>a+b,0n),covered=0n;
    for(const p of primes.slice(index)){
      let mx=0n;for(let z=0;z<p;z++){let mass=0n;for(let n=(z||p);n<=450;n+=p)mass+=table.get(n)??0n;if(mass>mx)mx=mass}covered+=mx;
    }
    const margin=total-covered;if(margin<=0n)throw Error('no strict separation');
    leaves++;sites+=table.size;if(least===null||margin<least)least=margin;
  }
  visit(input.tree,input.profile);return {leaves,splits,sites,minimum:String(least),max_weight:maximum};
}

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const directory=process.argv[2], ledger=JSON.parse(fs.readFileSync(process.argv[3],'utf8')), expected=JSON.parse(fs.readFileSync(process.argv[4],'utf8'));
const names=fs.readdirSync(directory).filter(n=>n.endsWith('.json')).sort();
if(names.length!==189||names.length!==Object.keys(expected.entries).length)throw Error('source count');
const hash=(buf,alg)=>crypto.createHash(alg).update(buf).digest('hex');
let leaves=0;
for(const name of names){
  const raw=fs.readFileSync(path.join(directory,name)), id=name.slice(0,-5), source=JSON.parse(raw);
  const sha=hash(raw,'sha256'), blob=hash(Buffer.concat([Buffer.from('blob '+raw.length+'\0'),raw]),'sha1'), ref=expected.entries[name];
  if(sha!==ref.sha256||sha!==ledger.classes[id].sha256||blob!==ref.blob||JSON.stringify(source.profile)!==JSON.stringify([0,...id.split('-').map(Number)]))throw Error('source id: '+name);
  const checked=strictCase(source);
  for(const field of Object.keys(checked))if(checked[field]!==ref[field])throw Error(name+': '+field);
  leaves+=checked.leaves;
}
if(leaves!==55509)throw Error('leaf count');
console.log(JSON.stringify({classes:names.length,leaves,minimum:expected.least_margin}));

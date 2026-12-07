import {readFileSync,writeFileSync} from 'node:fs';
import {join,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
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

const base=dirname(dirname(fileURLToPath(import.meta.url)));
const ledger=JSON.parse(readFileSync(join(base,'verified.json'),'utf8'));
if(!ledger.complete_upper_integer||Object.keys(ledger.classes).length!==189)throw Error('unsealed catalogue');
const rows={};let leaves=0,sites=0;
for(const name of Object.keys(ledger.classes).sort()){
  const raw=readFileSync(join(base,'seed',name+'.json'));
  const sha=createHash('sha256').update(raw).digest('hex');
  const cert=JSON.parse(raw),expected=ledger.classes[name];
  if(sha!==expected.sha256||cert.profile.slice(1).join('-')!==name||cert.profile[0]!==0)throw Error('source mismatch');
  const z=strictCase(cert);
  if(z.leaves!==expected.leaves||z.splits!==expected.splits||z.minimum!==String(expected.least_margin)||z.sites!==expected.weighted_sites)throw Error('independent row mismatch');
  rows[name]={sha256:sha,...z};leaves+=z.leaves;sites+=z.sites;
}
if(leaves!==ledger.weighted_leaves)throw Error('leaf census mismatch');
writeFileSync(process.argv[2],JSON.stringify({algorithm:'strict BigInt residue-class progressions, independent of weighted-capacity producer',leaves,sites,rows},null,2)+'\n');
console.log('W843_DIRECT_MODULAR_REPLAY',Object.keys(rows).length,leaves,sites);

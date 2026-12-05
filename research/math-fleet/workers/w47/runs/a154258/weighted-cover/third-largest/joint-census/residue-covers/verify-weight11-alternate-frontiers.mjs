import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import assert from 'node:assert/strict';

const read = name => readFileSync(new URL(name, import.meta.url));
const summary = JSON.parse(read('independent-audits/final-summary.json'));
const models = {...JSON.parse(read('weight11-hard-sector-input.json')), ...JSON.parse(read('weight11-compact-audit-models.json'))};
function auditSavedCase(c,model,first=null){
 const primes=[3,5,7,11,13,17,19,23,29,31].filter(q=>model.ps.includes(String(q)));let trie={},minimum=Infinity;
 for(let a of c.leaves){if(!Number.isSafeInteger(a.total)||!Number.isSafeInteger(a.capacity)||a.capacity>=a.total||a.minSurvivors<1)throw Error("integer acceptance");minimum=Math.min(minimum,a.minSurvivors);const f=a.fixed;let i=0,node=trie;if(first!==null){if(primes[0]!==3||f[3]!==first)throw Error("initial split");i=1;}
 while(i<primes.length&&Object.hasOwn(f,primes[i])){let p=primes[i++],x=f[p];if(!Number.isInteger(x)||x<0||x>=p||node.terminal)throw Error("invalid branch");node=node[x]??=(Object.create(null));}
 if(Object.keys(f).length!==i||Object.keys(node).length)throw Error("frontier mismatch");node.terminal=true;}
 function close(n,i){if(n.terminal)return;if(Object.keys(n).length!==primes[i])throw Error("incomplete subtree "+[c.p,c.M,i]);for(let a=0;a<primes[i];a++){if(!n[a])throw Error("absent residue");close(n[a],i+1);}}
 close(trie,first===null?0:1);if(minimum!==c.min)throw Error("lower bound mismatch");return{p:c.p,M:c.M,leaves:c.leaves.length,nodes:c.nodes,min:minimum,first};
}
const profiles = new Map;
const readPackets = new Map;
for (const row of summary.results) {
  const key = row.p+'-'+row.M;
  assert.ok(models[key],key);
  const group = profiles.get(key) ?? [];
  group.push(row.first);
  profiles.set(key,group);
  if (!readPackets.has(row.source)) {
    const bytes = read('independent-audits/'+row.source+'.json');
    const sha = createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
    const parsed = JSON.parse(bytes);
    readPackets.set(row.source,{sha, cases:parsed.cases ?? [parsed]});
  }
  const {sha, cases} = readPackets.get(row.source);
  assert.equal(sha,row.blob);
  const found = cases.filter(c => c.p === row.p && c.M === row.M && (c.first_residue ?? null) === row.first);
  assert.equal(found.length,1);
  const {source,blob,...claimed} = row;
  assert.deepEqual(auditSavedCase(found[0],models[key],row.first),claimed);
}
assert.deepEqual([...profiles.keys()].sort(),Object.keys(models).sort());
for(const [key,first] of profiles) {
  if(first.length===1) assert.equal(first[0],null,key);
  else assert.deepEqual(first.sort((a,b)=>a-b),[0,1,2],key);
}
assert.equal(profiles.size,202);
assert.equal(new Set(Object.values(models).map(x=>x.M)).size,101);
assert.equal(summary.terminal_integer_inequalities,summary.results.reduce((n,r)=>n+r.leaves,0));
console.log(JSON.stringify({profiles:profiles.size,conductors:101,packets:readPackets.size,
  terminal_integer_inequalities:summary.terminal_integer_inequalities,status:'PASS'}));

import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const [bankPath, certificatePath] = process.argv.slice(2);
const bank = JSON.parse(readFileSync(bankPath, 'utf8'));
const cert = JSON.parse(readFileSync(certificatePath, 'utf8'));
const digest = createHash('sha256').update(JSON.stringify(bank)).digest('hex');
if (digest !== 'c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58') throw Error('Family bank digest changed');

function verifyIndependent(bank,claimed) {
  function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
  function factors(n){const out=[];for(let d=2;d<=n;d++){if(n%d)continue;let e=0;while(n%d===0){n/=d;e++}out.push([d,e])}return out}
  const R=bank.map(([a,d,f],idx)=>{const m=5*a*d,q=m/gcd(m,278460);const matches=[];for(let j=0;j<q;j++)if((278460*j+1+f)%m===0)matches.push(j);if(matches.length!==1)throw Error('Reduced class multiplicity');return{q,r:matches[0],idx,fs:factors(q)}});
  const prim=[...new Set(R.filter(t=>t.fs.length===1).map(t=>t.fs[0][0]))].sort((a,b)=>b-a);
  const B=prim.reduce((a,p)=>a*BigInt(p),1n);if(String(B)!==claimed.mandatoryProduct)throw Error('Mandatory prime product');let core=R.slice();const disposed=[];
  while(true){let n=0;for(const p of prim){if(disposed.some(x=>x[0]===p))continue;const rr=core.filter(x=>x.q%p===0);if(!rr.length)continue;const hits=new Uint8Array(p);for(const r of rr)hits[r.r%p]=1;const safe=hits.indexOf(0);if(safe<0)continue;disposed.push([p,safe]);core=core.filter(x=>x.q%p!==0);n++}if(!n)break}
  const left=prim.filter(p=>!disposed.some(z=>z[0]===p)).sort((a,b)=>a-b);if(String(left)!=='2,5'||core.length!==162)throw Error('Unexpected irreducible core');
  const ex=new Map();for(const x of core)for(const [p,e] of x.fs)ex.set(p,Math.max(ex.get(p)||0,e));const large=[...ex.keys()].filter(p=>p>5).sort((a,b)=>a-b);
  for(const p of large){if(ex.get(p)!==1)throw Error('High power in core');const pass=Array.from({length:p},(_,r)=>core.every(z=>z.q%p!==0||z.r%p!==r));if(!pass.some(Boolean))throw Error('No simultaneously safe residue');}
  const edgeSet=new Set();for(const x of core){const v=x.fs.filter(([p])=>p>5);if(v.length>2)throw Error('Non-binary optional support');x.big=v.reduce((b,[p])=>b|1<<large.indexOf(p),0);if(v.length===2)edgeSet.add(x.big)}
  const edges=[...edgeSet],vertices=large.map((p,i)=>i).filter(i=>edges.some(mask=>mask>>i&1));if(vertices.length!==4)throw Error('Expected four binary endpoints');
  const subsets=Array.from({length:1<<vertices.length},(_,m)=>vertices.reduce((s,v,i)=>s|((m>>i&1)<<v),0));
  let best=null,solutions=0,models=0,validModels=0;const ledger=[],cache=new Map();
  function cost(f,need){const key=f*32+need;if(cache.has(key))return cache.get(key);let answer=null;for(const add of subsets){const chosen=f|add;if(edges.some((e,i)=>(need>>i&1)&&!(e&chosen)))continue;let m=1n;for(let j=0;j<large.length;j++)if(chosen>>j&1)m*=BigInt(large[j]);if(answer===null||m<answer)answer=m}cache.set(key,answer);return answer}
  for(let i=1;i<=ex.get(2);i++)for(let j=0;j<=ex.get(3);j++)for(let h=1;h<=ex.get(5);h++){
    const S=2**i*3**j*5**h,fail=new Uint8Array(S),need=new Uint32Array(S),binary=new Uint16Array(S);
    for(const r of core){const g=gcd(S,r.q),edge=edges.indexOf(r.big);for(let a=r.r%g;a<S;a+=g){if(!r.big)fail[a]=1;else if(edge<0)need[a]|=r.big;else binary[a]|=1<<edge}}
    let local=null,v=0;for(let a=0;a<S;a++){models++;if(fail[a])continue;v++;validModels++;const c=BigInt(S/10)*cost(need[a],binary[a]);if(local===null||c<local)local=c;if(best===null||c<best){best=c;solutions=0}if(c===best)solutions++}
    ledger.push([i,j,h,v,local===null?null:String(local)]);
  }
  if(String(B*best)!==claimed.minPeriod||String(best)!==claimed.minimumExtra||solutions!==claimed.bestForms||models!==claimed.smallCases||validModels!==claimed.viableSmallCases)throw Error('Independent global search disagrees');
  for(let i=0;i<ledger.length;i++){const r=claimed.modeLedger[i],z=ledger[i];if(r.e2!==z[0]||r.e3!==z[1]||r.e5!==z[2]||r.valid!==z[3]||r.minimumExtra!==z[4])throw Error('Per-mode discrepancy')}
  const M=BigInt(claimed.minPeriod),a=BigInt(claimed.firstResidue);for(const r of R){const g=gcd(r.q,Number(M%BigInt(r.q)));if(a%BigInt(g)===BigInt(r.r%g))throw Error('Claimed progression hits family '+r.idx)}
  return {families:R.length,mandatoryPrimes:prim.length,irreducibleFamilies:core.length,smallExponentPatterns:ledger.length,smallResidues:models,viableResidues:validModels,minimumMultiplier:String(best),optimalPatterns:solutions,modulusDigits:String(M).length,allModeOptimaVerified:true,allConcreteFamiliesTested:true};
}

const result = verifyIndependent(bank, cert.unrestrictedStart);
if (JSON.stringify(result) !== JSON.stringify(cert.independentAudit)) throw Error('Independent audit disagrees');
console.log(JSON.stringify(result));

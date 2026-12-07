'use strict';
function validate(rec){const {prime_count:k,last_prime:limit,gap:H,residues:rs}=rec;if(rs.length!==k)throw Error('length');const bits=new Uint8Array(limit+1),ps=[];for(let p=2;p<=limit;p++){if(bits[p])continue;ps.push(p);for(let j=p*p;j<=limit;j+=p)bits[j]=1}if(ps.length!==k||ps.at(-1)!==limit)throw Error('prime count');const multiplicities=new Uint16Array(H+1),histogram={};let incidence=0;
for(let j=0;j<k;j++){const p=ps[j],a=rs[j];if(!Number.isInteger(a)||a<0||a>=p)throw Error('residue');for(let t=a;t<=H;t+=p){incidence++;multiplicities[t]++}}
const bare=[];for(let j=0;j<=H;j++){const m=multiplicities[j];histogram[m]=(histogram[m]||0)+1;if(!m)bare.push(j)}
if(bare.length!==2||bare[0]!==0||bare[1]!==H)throw Error('bad interval');return {last_prime:limit,prime_count:k,certified_gap:H,covered_interior_sites:H-1,uncovered:bare,incidences:incidence,multiplicity_histogram:histogram}}
if(require.main===module){const fs=require('node:fs'),crypto=require('node:crypto'),bytes=fs.readFileSync(process.argv[2]);const result=validate(JSON.parse(bytes));result.residue_sha256=crypto.createHash('sha256').update(bytes).digest('hex');console.log(JSON.stringify(result,null,2))}

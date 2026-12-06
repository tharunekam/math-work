// Replay the 21-field calculation with a provably uniform eight-field tail.
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function fixed(name,sha){const b=readFileSync(name);if(createHash('sha1').update('blob '+b.length+'\0').update(b).digest('hex')!==sha)throw Error('wrong input '+name);return b.toString()}
const original=JSON.parse(fixed('normalized-dyadic.json','b7d36a6f8ebb62cb2b192974bf9611d070996ce3'));
const joint=JSON.parse(fixed('normalized-dyadic-sharpen.json','d80b6a4598cc959d560b4a284718f2bb6e9eadf2'));
const fees=[0,0];for(const r of original.low_layers.filter(t=>t.j<=9))for(const [p,peaks] of r.known)for(let k=0;k<2;k++)fees[k]+=peaks[k]*2**(18-2*r.j);
const excess=fees.map((s,k)=>s+joint.prefix[k].lower-1112*64),loss=excess.map(n=>Math.ceil(n/64));
if(fees.join()!=='8912,8656'||excess.join()!=='5296,5088'||loss.join()!=='83,80')throw Error('dyadic accounting');
const prev=fixed('three-exception-rare-residues.mjs','4ab86b1ca112d4789106a9a285abe9115b6dbe1f');
function change(s,from,to){if(s.split(from).length!==2)throw Error('patch anchor '+from);return s.replace(from,()=>to)}
const repaired=`const conditional=values[4];values[4]={...conditional,binary_prefix_lower:conditional.binary_prefix_lower.map((rs,k)=>rs.map(b=>1112+Math.max(0,b-1112-[83,80][k]))),prime_costs:[]};
const absoluteRows=[...values[2].checked,...values[3].extra,...values[3].raw,...values[5].checks,...values[6].large_factor_costs];
values[11].first.heavy=values[11].first.heavy.map(row=>({...row,price:absoluteRows.find(x=>x.p===row.p).bound.map(c=>c.upper)}));
const reduction=allSecond(values)`;
let next=change(prev,"const [allSecond,exactT,tinyCost]=new Function(core+", "const [allSecond,exactT,tinyCost]=new Function(core.replace('const possible=first.heavy.map','const possible=[].map')+");
next=change(next,'const reduction=allSecond(values)',repaired);
next=change(next,'console.log(JSON.stringify({scan_commands:',"console.log(JSON.stringify({independent_low_marginals:[8912,8656],joint_minus_independent:[5296,5088],signature_deductions:[83,80],scan_commands:");
await import('data:text/javascript;base64,'+Buffer.from(next).toString('base64'));

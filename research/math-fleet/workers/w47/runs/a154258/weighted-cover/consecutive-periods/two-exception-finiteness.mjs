// Run: node two-exception-finiteness.mjs at-least-two-exceptional.mjs at-least-two-exceptional.json exceptional-periods-refined.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function gitBlob(input){return createHash('sha1').update('blob '+Buffer.byteLength(input)+'\0').update(input).digest('hex')}
function main(code,prior,refined,tern,doubled){
 const start=code.indexOf('const PROOFS='),stop=code.indexOf('const inputs=');
 if(start<0||stop<=start)throw Error('companion verifier structure');
 const {projected,geometry,cost}=new Function(code.slice(start,stop)+';return {projected,geometry,cost}')();
 const S=1n<<72n,Z=1n<<60n,ceil=(n,d)=>(n+d-1n)/d,assert=(ok,s)=>{if(!ok)throw Error(s)};
 const obs=q=>doubled.joint.find(x=>x.q===q);
 const base={2:prior.dyadic_survival,3:{grid:tern.joint.cells,den:6561,min:tern.joint.lower,survive:prior.ternary_survival},
 5:{grid:obs(5).cells,den:obs(5).den,min:obs(5).lower,survive:refined.quinary.survive},
 7:{grid:obs(7).cells,den:obs(7).den,min:obs(7).lower,survive:doubled.q57.find(x=>x.q===7).survive}};
 const all=prior.checked_factorizations,table=[],available=new Set(all.map(z=>z.d));
 for(const [q,k,numer,denom] of [[2,265,1,8],[3,668,1,9],[5,40,2,25],[7,3506,4,49]]){
  const reduced=JSON.parse(JSON.stringify(base)),scale=q===2?Z:S,loss=ceil(scale,BigInt(k));
  if(q===2)reduced[2]=reduced[2].map(n=>String(BigInt(n)-loss));else reduced[q].survive=String(BigInt(reduced[q].survive)-loss);
  const least=q===2?reduced[2].map(BigInt).reduce((a,b)=>a<b?a:b):BigInt(reduced[q].survive);
  assert(least*BigInt(denom)>BigInt(numer)*scale,'rounded survival threshold');
  const rem=geometry(refined.exceptional,reduced).filter(x=>!x.removed).map(x=>x.d);
  assert(rem.every(d=>available.has(d)),'unchecked newly surviving order');
  const checks=[];for(const {d,exact} of all)for(const [p,t] of exact){
   const res=projected(p,t,d,reduced);assert(res.totals.every(x=>x.unresolved.length===0),'residue escaped audit');
   checks.push({p,t,d,den:res.den,peaks:res.totals.map(x=>x.high)})
  }table.push({q,k,least:String(least),scale:String(scale),remaining:rem,checks})
 }
 const eleven=doubled.other_finite.find(x=>x.q===11),lay=eleven.layers.find(x=>x.Q==='121'),targ=lay.trials.find(x=>x.m===1&&x.v===1);
 assert(targ.quota==='3'&&targ.cutoff==='24200001'&&targ.known.length===0,'q11 three-slot row');
 const scalar11=S-BigInt(eleven.upper)+3n*(ceil(2n*S,121n)-cost(121n,BigInt(targ.cutoff)));
 assert(scalar11*11n*800n>(2n*800n+11n)*S,'q11 trim');
 const ns=[2,3,5,7,11,13,17,19],ks=[265,668,40,3506,800,40,20,16],exps=[];let joint=1n,common=1n;
 for(let j=0;j<ns.length;j++){
  const q=ns[j],p=BigInt(q),k=BigInt(ks[j]);
  const scale=q===2?Z:S;let numer=q===2?base[2].map(BigInt).reduce((a,b)=>a<b?a:b):q<=7?BigInt(base[q].survive):q===11?scalar11:9n*S/50n;
  if(q>=13)assert((numer*k-scale)*p>2n*k*scale,'large odd scalar trim');
  let lo=0,gap=0;while(numer*p**BigInt(lo+1)<=4n*scale)lo++;
  while(p**BigInt(gap+1)<2n*k)gap++;
  const a=lo+gap+(q===2?1:0),b=lo+(q===2?1:0);joint*=p**BigInt(a);common*=p**BigInt(b);
  exps.push({q,k:Number(k),smaller:lo,gap,normalized:a});
 }
 const expected=[14,9,4,5,4,2,2,2];assert(exps.every((x,j)=>x.normalized===expected[j]),'exponents');
 assert(4n*50n<23n*9n,'q>=23 threshold');
 const odd=prior.geometry.filter(x=>!x.removed&&x.d%4!==0).map(x=>x.d);
 assert(odd.join(',')==='15,30','phasewise odd exceptions');
 const oddChecks=prior.finite_grid_checks.filter(x=>odd.includes(x.d));assert(oddChecks.length===3&&oddChecks.every(x=>x.per.every(r=>r[5]===0)),'conditional zero');
 return {one_coordinate_trimmings:table,eleven_survive:String(scalar11),eleven_scale:String(S),odd_conditioned:oddChecks.map(x=>x.p),exponents:exps,necessary_normalized_lcm_divides:String(joint),necessary_normalized_gcd_divides:String(common)};
}
const files=process.argv.slice(2).map(s=>readFileSync(s,'utf8'));
if(gitBlob(files[0])!=='c6ccbc3d2e1ae5d69f668a1b3ad7fab0afc878e2')throw Error('wrong predecessor verifier');
console.log(JSON.stringify(main(files[0],...files.slice(1).map(JSON.parse)),null,2));

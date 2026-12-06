// Run: node two-exception-certified-prime-pairs.mjs two-weighted-exceptions.mjs two-small-exception-pairs.json two-exception-primitive-characteristics.json two-exception-localized-fibers.json two-exception-prime-support-results.json two-exception-characteristic-costs.json two-exception-census.json at-least-two-exceptional.json coupled-ternary-towers.json doubled-prime-power-towers.json
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
function conditionalPairs(weighted,one,census,tern,odd,charCost,primeCost,localized,primitive,prior,dropExplicit,knownOnly){
 const Z=1n<<60n,min=(a,b)=>a<b?a:b,ceil=(a,b)=>(a+b-1n)/b,gcd=(a,b)=>b?gcd(b,a%b):a;
 const code=weighted.slice(weighted.indexOf('const S='),weighted.indexOf(' const left=[]'))+'return (n,p)=>{const e=entry(n);const c=ids.map(js=>upper(js.reduce((z,i)=>z*e.H[i],1),p,js.includes(0)&&e.delta[0]>0));return price({...e,caps:c,best:null}).upper}};return work';
 const builder=new Function(code)(),by=new Map,set=new Set(primitive.complete_supports);
 const reg=(d,p)=>{if(!by.has(d))by.set(d,new Map);if(!by.get(d).has(p))by.get(d).set(p,{p});return by.get(d).get(p)};
 for(const x of [...charCost.checked,...primeCost.extra])reg(x.d,x.p).base=x.bound.map(a=>BigInt(a.upper));
 for(const x of [...primeCost.raw,...primitive.checks]){const g=reg(x.d,x.p);g.peak=x.bound.map(a=>BigInt(a.peak));g.known=x.bound.map(a=>BigInt(a.upper));g.O=x.T/gcd(x.T,12)}
 for(const x of localized.prime_costs)reg(x.d,x.p).conditional=x.bound.map(a=>a.conditional.map(BigInt));
 for(const x of primeCost.small)for(const [p,T] of x.exact)reg(x.d,p);
 const qs=[3,5,7],tabs=[{...tern.joint,den:6561},...odd.joint],factory=new Map,rel=new Map;
 function calc(d,k,j){const beta=BigInt(one.dyadic_survival[k])+BigInt(localized.binary_prefix_lower[k][j]-1112)*Z/4096n,cache=beta+':'+d;
  if(!factory.has(String(beta))){const w=builder({...census,survival:[String(beta),...census.survival.slice(1)]},{});factory.set(String(beta),{w,bound:new Map})}
  const {w,bound}=factory.get(String(beta));
  function generic(d,p){const key=d+'|'+p;if(!bound.has(key))bound.set(key,w(d,Number(p)));return bound.get(key)}
  const list=[];for(const x of by.get(d)?.values()??[]){const p=BigInt(x.p),pp=p>1000000000000n?1000000000000n:p;let best=generic(d,pp);
   if(x.base)best=min(best,x.base[k]);if(x.conditional)best=min(best,x.conditional[k][j]);
   if(x.peak){best=min(best,x.known[k]);let mu=Z;const key=x.O+'|'+k;if(!rel.has(key)){for(let h=0;h<6;h++)for(let g=0;g<6;g++){
    if((h%3===0&&g%3===0)||Number((h%3)*(g%3)!==0)!==k)continue;let s=Z;for(let i=0;i<3;i++)if(x.O%qs[i]===0){const tab=tabs[i],z=BigInt(census.survival[i+1])+BigInt(tab.cells[h*6+g][0]-tab.lower)*Z/BigInt(tab.den);s=s*z/Z}mu=min(mu,s)}rel.set(key,mu)}mu=rel.get(key);
    best=min(best,ceil(x.peak[k]*Z**3n,16n*BigInt(x.O)**2n*mu*beta))}
   list.push([x.p,best])}
  if(!knownOnly&&!set.has(d))list.push([null,generic(d,1000001n)]);return list
 }
 const admitted=[],detail=[];for(const [a,b] of prior){const par=[0,0],picks=[null,null];for(let k=0;k<2;k++)for(let j=0;j<483;j++){const A=calc(a,k,j),B=calc(b,k,j);let witness=null;
  for(const [x,h] of A){for(const [y,g]of B)if(!(dropExplicit&&x==='41'&&y==='1801')&&(x===null||x!==y)&&h+g>=Z){witness=[x,y];break}if(witness)break}
  if(witness){par[k]++;if(!picks[k])picks[k]=[j,...witness]}}
 detail.push({pair:[a,b],signature_counts:par,examples:picks});if(par[0]||par[1])admitted.push([a,b])
 }
 return {input:prior.length,remaining:admitted.length,detail,admitted}
}
function examine1801(census,one,tern,odd,localized){
 const S=1n<<60n,ceil=(a,b)=>(a+b-1n)/b,comp=localized.localized_odd[1],low5=odd.joint[0],s5=BigInt(census.survival[2]),tail=ceil(BigInt(low5.lower)*S,15625n)-s5;
 const pop=new Uint8Array(65536);for(let z=1;z<65536;z++)pop[z]=pop[z>>1]+(z&1);
 const stats=[0,0],fib=p=>{const f=[0,1];for(let i=2;i<1800;i++)f.push((f[i-1]+f[i-2])%p);return f};
 const f=fib(41),w=fib(1801),maps=[new Map,new Map],solo=[new Map,new Map];
 for(let h=0;h<6;h++)for(let g=0;g<6;g++){
  if(h%3===0&&g%3===0)continue;const ci=6*h+g,par=Number((h%3)*(g%3)!==0),r3=BigInt(census.survival[1])+BigInt(tern.joint.cells[ci][0]-tern.joint.lower)*S/6561n;
  const m3=Number(ceil(9n*r3,S)),r5=s5+BigInt(low5.cells[ci][0]-low5.lower)*S/15625n,m5=Number(ceil(625n*r5,S));
  const complement=new Map(comp.phase_rows.find(x=>x[0]===ci)[1].map(([m,b])=>[m,b]));
  const A=Array.from({length:4},()=>new Map),B=Array.from({length:4},()=>new Map);
  for(let i=0;i<10;i++)for(let j=0;j<10;j++){const bb=i%2*2+j%2,r=(f[2*h+12*i]+f[2*g+12*j]**2)%41,m=A[bb].get(r)??0;A[bb].set(r,m|1<<((i%5)*5+j%5))}
  for(let i=0;i<150;i++)for(let j=0;j<150;j++){const bb=i%2*2+j%2,r=(w[2*h+12*i]+w[2*g+12*j]**2)%1801,m=B[bb].get(r)??new Map,co=i%25*25+j%25,pos=i%3*3+j%3;m.set(co,(m.get(co)??0)|1<<pos);B[bb].set(r,m)}
  for(let b=0;b<4;b++){const hit=1n<<BigInt(4*ci+b),all=B[b];const pre=[];
   for(const [r,cols] of all){const kept=[...cols].filter(([q,m])=>pop[m]>=m3);if(kept.length)pre.push([r,kept])}
   for(let r=0;r<41;r++){const mask=A[b].get(r)??0,inside=(pop[mask&65535]+pop[mask>>16])*25;
    let needed=Math.max(0,m5-inside);if(complement.has(mask)){const guaranteed=BigInt(complement.get(mask))*S/15625n-tail;
     if(guaranteed>0n)needed=Math.max(needed,Number(ceil(625n*guaranteed,S)))}
    if(needed===0){solo[par].set(r,(solo[par].get(r)??0n)|hit);continue}
    for(const [r2,cols] of pre){if(cols.length<needed)continue;const outward=cols.filter(([co])=>{const i=Math.floor(co/25),j=co%25;return !(mask>>((i%5)*5+j%5)&1)});
    if(outward.length<needed)continue;let works=false;for(let rows=1;rows<512&&!works;rows++)if(pop[rows]===m3){let n=0;for(const [co,m] of outward)if((m&rows)===rows)n++;if(n>=needed)works=true}
    if(works){const key=r+'|'+r2;maps[par].set(key,(maps[par].get(key)??0n)|hit);stats[par]++}
    }
   }
  }
 }
 const small=[3,7,23,47,769,1103,2207,3167],ff=small.map(fib),result=[];
 for(let k=0;k<2;k++){const cells=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++){if(h%3===0&&g%3===0||Number((h%3)*(g%3)!==0)!==k)continue;let ci=6*h+g;
 for(let i=0;i<16;i++)for(let j=0;j<16;j++)cells.push([4*ci+(i%2)*2+j%2,...small.map((p,t)=>(ff[t][2*h+12*i]+ff[t][2*g+12*j]**2)%p)])}
 const cache=new Map;function feasible(mask){if(cache.has(mask))return cache.get(mask);
 const size=mask.toString(2).split('1').length-1,th=Number((1112n*S/4096n-BigInt(one.dyadic_survival[k]))*4096n/S);
 if(BigInt(size)*S<64n*BigInt(one.dyadic_survival[k])){cache.set(mask,-1);return -1}
 const tr=Array.from({length:144},(_,i)=>Number(mask>>BigInt(i)&1n));const free=cells.filter(z=>!tr[z[0]]);
 for(let sig=0;sig<483;sig++){const a=sig%3,b=Math.floor(sig/3)%7,c=Math.floor(sig/21),hist=small.slice(3).map(p=>new Uint16Array(p)),peaks=[0,0,0,0,0];let count=0;
 for(const x of free){if(x[1]===a||x[2]===b||x[3]===c)continue;count++;for(let j=0;j<5;j++){const n=++hist[j][x[j+4]];if(n>peaks[j])peaks[j]=n}}
 if(count-peaks.reduce((z,n)=>z+n,0)<=th){cache.set(mask,sig);return sig}}
 cache.set(mask,-1);return -1}
 let passed=[];for(const [r,m] of solo[k]){const sig=feasible(m);if(sig>=0)passed.push([r,'any',sig])}
 for(const [key,m] of maps[k]){const [a,b]=key.split('|').map(Number),sig=feasible(m|(solo[k].get(a)??0n));if(sig>=0)passed.push([a,b,sig])}
 result.push({joint_records:maps[k].size,valid:passed})
 }
 return {first:[41,40],second:[1801,1800],local_supplemented:stats,result};
}
function run(weighted,prior,primitive,localized,primeCost,charCost,census,one,tern,odd){
 const id=createHash('sha1').update('blob '+Buffer.byteLength(weighted)+'\0').update(weighted).digest('hex');
 if(id!=='38cdd9366b4fcf09af92a8bd4592814af35d31bb')throw Error('weighted source mismatch');
 const joint=examine1801(census,one,tern,odd,localized);if(joint.result.some(x=>x.valid.length))throw Error('open explicit pair');
 const args=[weighted,one,census,tern,odd,charCost,primeCost,localized,primitive,prior.admitted];
 const censusAll=conditionalPairs(...args,true,false),enumerated=conditionalPairs(...args,true,true);
 if(enumerated.remaining!==0)throw Error('joint cover with both characteristics enumerated');
 return {input:prior.remaining,remaining:censusAll.remaining,admitted:censusAll.admitted,surviving_signatures:censusAll.detail,enumerated_pairs_remaining:enumerated.remaining,certified_specific_pair:joint};
}
const files=process.argv.slice(2).map(s=>readFileSync(s,'utf8'));console.log(JSON.stringify(run(files[0],...files.slice(1).map(JSON.parse)),null,2));

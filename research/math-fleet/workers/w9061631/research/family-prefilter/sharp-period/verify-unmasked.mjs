import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

const [bankPath, certificatePath, maskedPath] = process.argv.slice(2);
const bank = JSON.parse(readFileSync(bankPath, 'utf8'));
const expected = JSON.parse(readFileSync(certificatePath, 'utf8'));
const masked = JSON.parse(readFileSync(maskedPath, 'utf8')).minimum;
const hash = createHash('sha256').update(JSON.stringify(bank)).digest('hex');
if (hash !== 'c0c9d46f7067c8b40d3e3ebe2f0460f2c4234153ad4788e1c3ff0d96de2a4f58') throw Error('Family bank digest differs');

function gcd(a, b) { return b ? gcd(b, a % b) : a; }
function primeDivisors(q) {
  const out = [];
  for (let p = 2; p * p <= q; p++) {
    if (q % p) continue;
    out.push(p);
    while (q % p === 0) q /= p;
  }
  if (q > 1) out.push(q);
  return out;
}

const congruences = bank.map(([a, d, f], idx) => {
  if ((5 * a * a * d + 1) % f) throw Error('Invalid Type I witness');
  const m = 5 * a * d;
  const q = m / gcd(m, 278460);
  let residue = 0;
  while (residue < q && (278460 * residue + 1 + f) % m) residue++;
  if (residue === q) throw Error('No reduced congruence');
  return {idx, m, q, residue};
});
const mandatory = [...new Set(congruences.map(z => primeDivisors(z.q))
  .filter(xs => xs.length === 1).map(xs => xs[0]))].sort((a,b) => a-b);
const B = mandatory.reduce((m,p) => m * BigInt(p), 1n);

function minimumBlind(classes,B,mandatory){
  const gcd=(a,b)=>b?gcd(b,a%b):a,factor=n=>{const f=[];for(let p=2;p*p<=n;p++){if(n%p)continue;f.push(p);while(n%p===0)n/=p}if(n>1)f.push(n);return f};
  let core=classes.slice();const safe=[];
  for(;;){let changed=false;for(const p of mandatory){if(safe.some(z=>z[0]===p))continue;const inside=core.filter(x=>x.q%p===0);if(!inside.length)continue;const excluded=new Set(inside.map(x=>x.residue%p));if(excluded.size===p)continue;let a=0;while(excluded.has(a))a++;safe.push([p,a]);core=core.filter(x=>x.q%p!==0);changed=true}if(!changed)break}
  const large=[...new Set(core.flatMap(r=>factor(r.q)))].filter(p=>p>5).sort((a,b)=>a-b);
  const safeLarge=large.map(p=>{let values=new Set(core.filter(r=>r.q%p===0).map(r=>r.residue%p)),a=0;while(values.has(a))a++;if(a>=p)throw Error('No universal residue for '+p);return a});
  const edges=[],edgeID=new Map;const info=core.map(r=>{const big=factor(r.q).filter(p=>p>5),bits=big.reduce((b,p)=>b|(1<<large.indexOf(p)),0);let pair=-1;if(big.length>1){if(big.length!==2)throw Error('Not a graph');if(!edgeID.has(bits)){edgeID.set(bits,edges.length);edges.push(bits)}pair=edgeID.get(bits)}return {...r,bits,pair}});
  const p=large.map(BigInt),cache=new Map;function minCover(mask,wanted){
    const key=mask+','+wanted;if(cache.has(key))return cache.get(key);
    let result;for(let i=0;i<edges.length;i++)if(wanted&(1<<i)&&!(edges[i]&mask)){const v=edges[i],x=v&-v,y=v^x,a=minCover(mask|x,wanted),b=minCover(mask|y,wanted);result=a[0]<=b[0]?a:b;break}
    if(!result){let cost=1n;for(let i=0;i<p.length;i++)if(mask&(1<<i))cost*=p[i];result=[cost,mask]}cache.set(key,result);return result;
  }
  let best=null,wins=[],examined=0,viable=0;const modes=[];
  for(let e2=1;e2<=6;e2++)for(let e3=0;e3<=2;e3++)for(let e5=1;e5<=4;e5++){
    const small=2**e2*3**e3*5**e5,tests=info.map(r=>{const g=gcd(small,r.q);return [g,r.residue%g,r.bits,r.pair]}),sc=BigInt(small/10);
    let valid=0,local=null;
    for(let a=0;a<small;a++){
      examined++;let forced=0,needed=0,bad=false;
      for(const [g,r,b,pair] of tests){if(a%g!==r)continue;if(!b){bad=true;break}if(pair<0)forced|=b;else needed|=1<<pair}
      if(bad)continue;valid++;viable++;const [cost,m]=minCover(forced,needed),price=sc*cost; if(local===null||price<local)local=price;
      if(best===null||price<best){best=price;wins=[]}if(price===best)wins.push({small,a,m,chosen:large.filter((p,i)=>m&(1<<i)),e2,e3,e5});
    }modes.push({e2,e3,e5,small,valid,minimumExtra:local===null?null:String(local)});
  }
  const w=wins[0],residue=[...safe,[w.small,w.a],...w.chosen.map(p=>[p,safeLarge[large.indexOf(p)]])];
  const eg=(a,m)=>{let u=m,v=a,x=0n,y=1n;while(v){const n=u/v;[u,v]=[v,u%v];[x,y]=[y,x-n*y]}if(u!==1n)throw Error('not coprime');return(x%m+m)%m};
  let M=1n,a=0n;for(const [mod,rem] of residue){const m=BigInt(mod),r=BigInt(rem);a+=M*((((r-a)%m+m)%m)*eg(M%m,m)%m);M*=m}
  if(M!==BigInt(B)*best)throw Error('Unnecessary prime or missing pure prime');
  for(const rule of classes){const g=gcd(Number(M%BigInt(rule.q)),rule.q);if(Number(a%BigInt(g))===rule.residue%g)throw Error('Progression hits a forbidden congruence')}
  return {minPeriod:String(M),firstResidue:String(a),mandatoryProduct:B,minimumExtra:String(best),coreFamilies:core.length,safeMandatory:safe,large,safeLarge,edges:edges.map(b=>large.filter((p,i)=>b&(1<<i))),smallCases:examined,viableSmallCases:viable,cachedWeightedCovers:cache.size,bestForms:wins.length,firstForms:wins.slice(0,10),modeLedger:modes};
}

function origin(R){let forced=new Map;for(const z of R){let q=z.q,choices=[];for(let p=2;p<=q;p++){if(q%p)continue;let e=0;while(q%p===0){q/=p;e++}let j=0;while(j<e&&z.residue%p**(j+1)===0)j++;if(j<e)choices.push([p,j+1])}if(!choices.length)throw Error('zero origin');if(choices.length===1){const [p,e]=choices[0];forced.set(p,Math.max(forced.get(p)||0,e))}}return [...forced].reduce((m,[p,e])=>m*BigInt(p)**BigInt(e),1n)}

const answer = minimumBlind(congruences, String(B), mandatory);
if (JSON.stringify(answer) !== JSON.stringify(expected.unrestrictedStart)) throw Error('Primary certificate disagreement');
const anchored = origin(congruences);
if (String(anchored) !== expected.anchoredAtZero || anchored % BigInt(answer.minPeriod) ||
    BigInt(masked) % anchored) throw Error('Origin or mask quotient disagreement');
for (const {q, residue} of congruences) {
  const common = gcd(q, Number(anchored % BigInt(q)));
  if (residue % common === 0) throw Error('Anchored progression hits a family');
}
if (anchored / BigInt(answer.minPeriod) !== 684847n || BigInt(masked) / anchored !== 4343n) throw Error('Quotient changed');
console.log(JSON.stringify({cases: answer.smallCases, minima: answer.modeLedger.length,
  freeDigits: answer.minPeriod.length, originDigits: String(anchored).length, maskedDigits: masked.length,
  originToFree: '684847', maskedToOrigin: '4343'}));

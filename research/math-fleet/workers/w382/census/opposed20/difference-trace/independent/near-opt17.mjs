import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {population32} from './frontier.mjs';

function nearOpt17(masks,counts,forced,costBound=3) {
 const full=(1<<29)-1, free=full^forced, atoms=Array.from({length:29},(_,i)=>1<<i);
 const mandatory=atoms.filter(b=>forced&b),opt=atoms.filter(b=>free&b);
 const toSmall=m=>opt.reduce((v,b,i)=>v|((m&b)?1<<i:0),0);
 const low=new Uint32Array(1<<15),hi=new Uint32Array(1<<14);
 for(let i=1;i<low.length;i++)low[i]=toSmall(i);for(let i=1;i<hi.length;i++)hi[i]=toSmall(i<<15);
 const only=new Map();masks.forEach((m,i)=>{if(!(m&(m-1)))only.set(m,counts[i]);});
 const ns=1<<opt.length,smallMasks=masks.map(x=>low[x&32767]|hi[x>>>15]),summary=[];
 let best=costBound,winners=[];const W=new Uint32Array(ns);
 for(let omitted=0;omitted<1<<mandatory.length;omitted++){
  let fixed=forced,penalty=0;mandatory.forEach((m,i)=>{if(omitted&1<<i){fixed^=m;penalty+=only.get(m);}});
  if(penalty>costBound)continue;W.fill(0);let eligible=0;
  for(let i=0;i<masks.length;i++)if(!(masks[i]&fixed)){W[smallMasks[i]]+=counts[i];eligible++;}
  for(let b=1;b<ns;b*=2)for(let first=0;first<ns;first+=2*b)for(let i=0;i<b;i++)W[first+b+i]+=W[first+i];
  const vacancies=17-population32(fixed);let local=1e9,ties=0,checked=0;
  for(let used=0;used<ns;used++)if(population32(used)===vacancies){checked++;
    const c=W[(ns-1)^used];if(c<local){local=c;ties=0;}if(c===local)ties++;
    if(c>best)continue;if(c<best){best=c;winners=[];}
    let m=fixed;opt.forEach((b,i)=>{if(used&1<<i)m|=b;});winners.push(m);
  }
  summary.push({omitted:forced^fixed,singleton_penalty:penalty,menus_after_forced:eligible,families_checked:checked,minimum_misses:local,minimizers:ties});
 }
 winners.sort((a,b)=>a-b);const checks=winners.map(x=>{let n=0,ids=[];masks.forEach((m,i)=>{if(!(m&x)){n+=counts[i];ids.push([m,counts[i]]);}});if(n!==best)throw Error('cost scan');return {mask:x,missed:ids};});
 return {size:17,incumbent_misses:costBound,minimum_misses:best,optimal:winners,checks,cases:summary};
}

const directory=process.argv[2] ?? fileURLToPath(new URL('./result/',import.meta.url));
const index=JSON.parse(readFileSync(join(directory,'menus.index.json')));
const summary=JSON.parse(readFileSync(join(directory,'summary.json')));
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
const data=Buffer.concat(index.parts.map(part=>{
  const bytes=readFileSync(join(directory,part.name));
  if(bytes.length!==part.bytes||digest(bytes)!==part.sha256)throw Error('menu part: '+part.name);
  return bytes;
}));
if(data.length!==index.bytes||digest(data)!==index.sha256)throw Error('menu catalogue');
const masks=new Uint32Array(index.rows),counts=new Uint32Array(index.rows);
const firsts=new Map();
let offset=0,mask=0,num=0;
function u(){let x=0,p=1;
  for(;;){if(offset>=data.length)throw Error('truncation');
    const byte=data[offset++];x+=(byte&127)*p;if(!(byte&128))return x;p*=128;}
}
while(offset<data.length){
  mask+=u();masks[num]=mask;const n=u();counts[num++]=n;
  const l=u(),r=u();if(n<=3)firsts.set(mask,[l,r]);
}
if(num!==index.rows)throw Error('menu count');
const ans=nearOpt17(masks,counts,summary.forced);
ans.first_witness=Object.fromEntries([...new Set(ans.checks.flatMap(x=>x.missed.map(y=>y[0])))]
  .map(m=>[m,firsts.get(m)]));
console.log(JSON.stringify(ans));

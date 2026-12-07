'use strict';
function targetedRepair(rec,pp,interval,cut,seed,extras=[]) {
 const a=interval.a,b=interval.b,H=b-a,k=pp.length,counts=new Uint16Array(H+1),privateCount=new Uint16Array(k),last=new Uint16Array(H+1),required=[],rows=new Uint32Array(k);
 const mod=(v,p)=>(v%p+p)%p;let rng=seed>>>0;const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296};
 for(let j=0;j<k;j++){
  const p=pp[j],r=mod(rec.residues[j]-a,p);rows[j]=r;
  if(r===0||H%p===r){if(j<cut)return null;required.push(j);continue;}
  for(let x=r;x<H;x+=p){counts[x]++;last[x]=j;}
 }
 for(let x=1;x<H;x++)if(counts[x]===1)privateCount[last[x]]++;
 const reqSet=new Set(required),optional=[];
 for(let j=cut;j<k;j++)if(!reqSet.has(j)&&privateCount[j]<=1)optional.push([j,rnd()]);
 optional.sort((a,b)=>privateCount[a[0]]-privateCount[b[0]]||a[1]-b[1]);
 const released=[...required];
 for(const [j]of optional){let cn=0;const r=rows[j],p=pp[j];for(let x=r;x<H;x+=p)if(counts[x]===1&&++cn>1)break;
   if(cn<=1){released.push(j);for(let x=r;x<H;x+=p)counts[x]--;}}
 const holes=[];for(let x=1;x<H;x++)if(counts[x]===0)holes.push(x);
 const primes=pp.concat(extras),res=[...released,...extras.map((_,i)=>k+i)],m=res.length,n=holes.length;
 const degree=new Uint16Array(n),tables=[];
 for(let h=0;h<m;h++){
  const j=res[h],p=primes[j],groups=new Map();
  for(let i=0;i<n;i++){const r=holes[i]%p;if(r===0||r===H%p)continue;const prev=groups.get(r);
   if(prev===undefined)groups.set(r,i);else if(typeof prev==='number')groups.set(r,[prev,i]);else prev.push(i);}
  for(const [r,l]of groups)if(Array.isArray(l)){tables.push({h,r,l,tie:rnd()});for(const i of l)degree[i]++;}
 }
 for(const e of tables)e.g=e.l.reduce((acc,i)=>acc+1/degree[i],0);tables.sort((a,b)=>b.l.length-a.l.length||b.g-a.g||a.tie-b.tie);
 const assigned=new Int32Array(m).fill(-1),covered=new Uint8Array(n);
 for(let minimum=5;minimum>=2;minimum--)for(const e of tables){
  if(assigned[e.h]>=0)continue;let gain=0;for(const i of e.l)if(!covered[i])gain++;if(gain<minimum)continue;
  assigned[e.h]=e.r;for(const i of e.l)if(!covered[i])covered[i]=1;
 }
 const singles=[];for(let i=0;i<n;i++)if(!covered[i])singles.push(i);
 let idle=[];for(let h=0;h<m;h++)if(assigned[h]<0)idle.push(h);
 
 // Greedy dense almost-complete matching; short augmenting paths handle the last labels.
 const free=new Set(idle),used=new Map();
 const assign=(i,seen)=>{
  const z=holes[i];
  for(const h of free){const p=primes[res[h]];if(z%p!==0&&(H-z)%p!==0){free.delete(h);used.set(h,i);return true}}
  for(const [h,former]of used){if(seen.has(h))continue;const p=primes[res[h]];if(z%p===0||(H-z)%p===0)continue;seen.add(h);if(assign(former,seen)){used.set(h,i);return true}}
  return false;
 };
 const outstanding=[];for(const i of singles)if(!assign(i,new Set()))outstanding.push(holes[i]);
 for(const [h,i]of used)assigned[h]=holes[i]%primes[res[h]];
 const patch=[];for(let h=0;h<m;h++){const j=res[h],p=primes[j],old=j<k?rows[j]:-1;let nr=assigned[h];if(nr<0)nr=old>0&&old!==H%p?old:H%p===1?2:1;
   const ar=mod(nr+a,p);if(j>=k||ar!==rec.residues[j])patch.push([j,ar]);}
 return {debt:outstanding.length,outstanding,a,b,patch,required:required.length,holes:n,released:m};
}
function repairByExchange(rec,pp,partial,seed,rounds=1600,cut=350){
 const {a,b}=partial,H=b-a,k=pp.length,mod=(x,p)=>(x%p+p)%p,rows=rec.residues.map((r,j)=>mod(r-a,pp[j]));
 for(const [j,r] of partial.patch)rows[j]=mod(r-a,pp[j]);
 const count=new Uint16Array(H+1),which=new Uint16Array(H+1),priv=new Uint16Array(k),missing=new Set();
 for(let j=0;j<k;j++){const p=pp[j],r=rows[j];if(r===0||r===H%p)throw Error('Initial endpoint');for(let x=r;x<H;x+=p){count[x]++;which[x]^=j+1;}}
 for(let x=1;x<H;x++){if(count[x]===0)missing.add(x);if(count[x]===1)priv[which[x]-1]++;}
 const change=(j,r)=>{const p=pp[j];if(!r||H%p===r||r>=p)throw Error('Bad changed row');
   for(let x=rows[j];x<H;x+=p){const before=count[x];if(before===1){priv[j]--;missing.add(x);}
     which[x]^=j+1;count[x]--;if(before===2)priv[which[x]-1]++;}
   for(let x=r;x<H;x+=p){const before=count[x];if(before===1)priv[which[x]-1]--;
     if(before===0){priv[j]++;missing.delete(x);}count[x]++;which[x]^=j+1;}
   rows[j]=r;
 };
 let rng=seed>>>0;const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296};
 const taboo=new Int32Array(k).fill(-99);let round=0;
 for(;round<rounds&&missing.size;round++){
  const target=[...missing][Math.floor(rnd()*missing.size)],nMoves=[],oldMissing=missing.size;
  for(let j=cut;j<k;j++)if(priv[j]<=1&&round-taboo[j]>2){const p=pp[j],r=target%p;
   if(!r||H%p===r||r===rows[j])continue;
   let score=(1-priv[j])*11+rnd();for(let x=r;x<H;x+=p){if(count[x]===0){score+=8;continue;}
    if(count[x]===1){const u=which[x]-1;if(pp[u]>1000&&priv[u]===1)score+=3;else if(priv[u]===2)score+=.25;}}
   nMoves.push([score,j,r]);}
  if(!nMoves.length)break;
  nMoves.sort((a,b)=>b[0]-a[0]);const candidate=nMoves[0];
  change(candidate[1],candidate[2]);taboo[candidate[1]]=round;
  if(missing.size>oldMissing)throw Error('Inadmissible hole increase');
 }
 const patch=[];for(let j=0;j<k;j++){const r=mod(rows[j]+a,pp[j]);if(r!==rec.residues[j])patch.push([j,r])}
 return {a,b,patch,debt:missing.size,rounds:round,missing:[...missing]};
}

function generateFinalGaps(base){
 const pp=[];for(let n=2;pp.length<base.prime_count;n++){let ok=true;for(const p of pp){if(p*p>n)break;if(n%p===0){ok=false;break}}if(ok)pp.push(n);}
 const specs=[[760336,534,137,350,false],[760352,184,137,350,false],[760534,-330,507,40,true],[760538,250,234,350,false],[760552,-72,137,40,true],[760618,228,234,350,false],[760634,184,137,350,false],[760642,204,234,350,false],[760644,180,234,350,false],[760666,180,137,350,false],[760682,106,137,350,false],[760686,184,331,350,false],[760688,28,137,40,true],[760694,184,544,40,true]],rows=[];
 for(const [d,a,seed,cut,exchange] of specs){let candidate=targetedRepair(base,pp,{a,b:a+d},cut,seed);
   if(exchange)candidate=repairByExchange(base,pp,candidate,47,300);
   if(!candidate||candidate.debt!==0)throw Error('The reserve does not cover target '+d);
   rows.push([d,a,candidate.patch]);
 }
 return rows;
}
if(require.main===module){const fs=require('node:fs');
 const base=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
 process.stdout.write(JSON.stringify(generateFinalGaps(base))+'\n');}

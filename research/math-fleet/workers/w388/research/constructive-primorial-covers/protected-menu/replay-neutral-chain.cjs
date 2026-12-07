'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
function freeSingletonRows(rec, pp, cut, seed) {
  const H=rec.gap,k=pp.length,counts=new Uint16Array(H+1),privateCount=new Uint32Array(k),last=new Uint16Array(H+1);
  for(let j=0;j<k;j++){const p=pp[j],r=rec.residues[j];for(let x=r;x<H;x+=p){counts[x]++;last[x]=j}}
  for(let x=1;x<H;x++){if(!counts[x])throw Error('uncovered starting site');if(counts[x]===1)privateCount[last[x]]++}
  let rng=seed>>>0;const rnd=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296};
  const pool=[];for(let j=cut;j<k;j++)if(privateCount[j]<=1)pool.push([j,rnd()]);
  pool.sort((a,b)=>privateCount[a[0]]-privateCount[b[0]]||a[1]-b[1]);
  const released=[];
  for(const [j]of pool){const p=pp[j],r=rec.residues[j];let n=0;for(let x=r;x<H;x+=p)if(counts[x]===1&&++n>1)break;
    if(n>1)continue;released.push(j);for(let x=r;x<H;x+=p)counts[x]--;
  }
  const holes=[];for(let x=1;x<H;x++)if(!counts[x])holes.push(x);
  const n=holes.length,m=released.length,touched=new Uint8Array(n),used=new Uint8Array(m),deg=new Uint16Array(n),opts=[];
  for(let h=0;h<m;h++){const j=released[h],p=pp[j],map=new Map();for(let i=0;i<n;i++){const r=holes[i]%p;if(!r||r===H%p)continue;if(!map.has(r))map.set(r,[]);map.get(r).push(i)}
    for(const [r,ids]of map)if(ids.length>=2){for(const i of ids)deg[i]++;opts.push({h,r,ids,tie:rnd()})}
  }
  for(const e of opts)e.key=e.ids.reduce((z,i)=>z+1/deg[i],0);
  opts.sort((a,b)=>b.ids.length-a.ids.length||b.key-a.key||a.tie-b.tie);
  const newrows=rec.residues.slice();let groups=0;
  for(let bound=5;bound>=2;bound--)for(const e of opts){if(used[e.h])continue;let gain=0;for(const i of e.ids)if(!touched[i])gain++;if(gain<bound)continue;groups++;used[e.h]=1;newrows[released[e.h]]=e.r;for(const i of e.ids)touched[i]=1}
  for(let i=0;i<n;i++)if(!touched[i]){let found=false;for(let h=0;h<m;h++)if(!used[h]){const j=released[h],p=pp[j],r=holes[i]%p;if(r===0||r===H%p)continue;used[h]=1;newrows[j]=r;found=true;break}if(!found)return {why:'unmatched singleton'}}
  const idle=[];for(let h=0;h<m;h++)if(!used[h]){const j=released[h];idle.push(j);newrows[j]=H%pp[j]===1?2:1}
  const banned=new Set(idle);const verify=new Uint8Array(H+1);for(let j=0;j<k;j++)if(!banned.has(j)){const p=pp[j],r=newrows[j];if(!r||H%p===r)throw Error('boundary violation');for(let x=r;x<H;x+=p)verify[x]=1}
  for(let t=1;t<H;t++)if(!verify[t])throw Error('false reserve '+t);
  return {prime_count:k,gap:H,seed,cut,released:m,holes:n,multi_groups:groups,originally_removable:pool.length,idle,cert:{prime_count:k,last_prime:pp[k-1],gap:H,covered_interval:[1,H-1],residues:newrows}};
}
function extendWithIdle(phase,pp,band=3000){
  const rec=phase.cert,H=rec.gap,k=pp.length,m=phase.idle.length;
  if(!m)return null;
  const kept=new Set(phase.idle), min=-band,n=H+2*band+1,active=new Uint8Array(n).fill(1);
  for(let j=0;j<k;j++)if(!kept.has(j)){const p=pp[j],r=((rec.residues[j]-min)%p+p)%p;for(let x=r;x<n;x+=p)active[x]=0}
  const sites=[];for(let i=0;i<n;i++)if(active[i])sites.push(i+min);
  const pairs=[];for(let i=0;i<sites.length;i++)for(let r=Math.min(m+1,sites.length-i-1);r>0;r--){let g=sites[i+r]-sites[i];if(g<=H)break;pairs.push([g,i,r])}
  pairs.sort((x,y)=>y[0]-x[0]);for(const [G,i,r]of pairs){const a=sites[i],b=a+G,t=sites.slice(i+1,i+r),map=new Map();
    const assign=(z,visited)=>{for(const j of phase.idle){const p=pp[j];if(visited.has(j)||(z-a)%p===0||(b-z)%p===0)continue;visited.add(j);if(!map.has(j)||assign(map.get(j),visited)){map.set(j,z);return true}}return false};
    if(!t.every(z=>assign(z,new Set())))continue;
    const out=rec.residues.map((r,j)=>((r-a)%pp[j]+pp[j])%pp[j]);for(const j of phase.idle){const p=pp[j];out[j]=map.has(j)?((map.get(j)-a)%p+p)%p:G%p===1?2:1}
    return {a,b,gap:G,repaired:t.length,reserve:m,cert:{prime_count:k,last_prime:pp.at(-1),gap:G,covered_interval:[1,G-1],residues:out}};
  }
  return null;
}
function verifyTail(rec,primes,witnesses,extent=500){
 const G=rec.gap,low=-extent,U=G+extent,counts=new Uint16Array(U-low+1),empty=[];
 for(let j=0;j<primes.length;j++){const p=primes[j],r=((rec.residues[j]-low)%p+p)%p;for(let z=r;z<counts.length;z+=p)counts[z]++}
 for(let z=0;z<counts.length;z++)if(!counts[z])empty.push(z+low);
 let total=0,changes=0,maximum=0,interior=0;
 for(const [key,entry]of Object.entries(witnesses)){
   const {a,b,patch}=entry,d=Number(key);
   if(b-a!==d||a<low||b>U||a>=b||new Set(patch.map(x=>x[0])).size!==patch.length)throw Error('entry bounds '+key);
   const delta=new Map();
   for(const [j,newr]of patch){
     const p=primes[j],old=rec.residues[j];if(!Number.isInteger(j)||p===undefined||!Number.isInteger(newr)||newr<0||newr>=p)throw Error('label');
     for(const [r,sgn]of [[old,-1],[newr,1]]){
       const first=a+(((r-a)%p+p)%p);
       for(let x=first;x<=b;x+=p)delta.set(x,(delta.get(x)||0)+sgn);
     }
   }
   const stock=(x)=>counts[x-low]+(delta.get(x)||0);
   if(stock(a)||stock(b))throw Error('protected endpoint '+key);
   for(const [x]of delta)if(x>a&&x<b&&stock(x)<=0)throw Error('changed interior '+key+' '+x);
   for(const x of empty)if(x>a&&x<b&&stock(x)<=0)throw Error('initially bare interior '+key+' '+x);
   changes+=patch.length;maximum=Math.max(maximum,patch.length);interior+=d-1;total++;
 }
 return {verified:total,assigned_rows:changes,largest_row_patch:maximum,logical_interior_sites:interior,initially_bare_in_extended_board:empty.length};
}
function checkOrdinary(rec,pp){
 const G=rec.gap, owner=new Uint32Array(G+1),rows=new Map();
 if(rec.residues.length!==pp.length||rec.last_prime!==pp.at(-1)||rec.covered_interval[0]!==1||rec.covered_interval[1]!==G-1)throw Error('vector shape');
 for(let j=pp.length-1;j>=0;j--){const p=pp[j],r=rec.residues[j];if(!Number.isInteger(r)||r<=0||r>=p||G%p===r)throw Error('boundary residue');rows.set(p,r);for(let t=r;t<G;t+=p)owner[t]=p}
 const body=new Uint8Array(4*(G-1));for(let t=1;t<G;t++){const p=owner[t];if(p===0||t%p!==rows.get(p))throw Error('interior site '+t);const j=4*(t-1);body[j]=p&255;body[j+1]=p>>8&255;body[j+2]=p>>16&255;body[j+3]=p>>>24;}return body;
}
function firstPrimes(k){
 const primes=[];for(let n=2;primes.length<k;n++){let prime=true;for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break}}if(prime)primes.push(n)}return primes;
}
if(require.main===module){
 let base=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
 const chain=JSON.parse(fs.readFileSync(process.argv[3],'utf8'));
 const tail=JSON.parse(fs.readFileSync(process.argv[4],'utf8'));
 const expected=JSON.parse(fs.readFileSync(process.argv[5],'utf8'));
 const largest=JSON.parse(fs.readFileSync(process.argv[6],'utf8'));
 const pp=firstPrimes(base.prime_count),groups={};
 for(const [d,source,a,patch]of tail)(groups[source]??={})[d]={a,b:a+d,patch};
 let applied=0;
 for(const step of chain.chain){
   const release=freeSingletonRows(base,pp,step.cut,step.seed);
   const next=extendWithIdle(release,pp);
   if(next.gap!==step.gap||next.a!==step.a||next.b!==step.b)throw Error('Bad chain step '+step.round);
   const name='step'+step.round+'released';
   if(groups[name]){
      const check=verifyTail(release.cert,pp,groups[name],600);
      const row=expected.checks.find(x=>x.source===name);
      const sha=crypto.createHash('sha256').update(JSON.stringify(release.cert)+'\n').digest('hex');
      if(!row||row.source_sha!==sha||row.verified!==check.verified||row.assigned_rows!==check.assigned_rows||
          row.logical_interior_sites!==check.logical_interior_sites)throw Error('Changed certificate at '+name);
      applied+=check.verified;
   }
   base=next.cert;
 }
 if(applied!==expected.count||JSON.stringify(largest)!==JSON.stringify(base))throw Error('Final certificate disagreement');
 const owner=crypto.createHash('sha256').update(checkOrdinary(base,pp)).digest('hex');
 if(owner!==chain.first_owner_le32_sha256)throw Error('Independent owner check disagreement');
 console.log(JSON.stringify({gap:base.gap,verified_changes:applied,owner_sha256:owner},null,2));
}

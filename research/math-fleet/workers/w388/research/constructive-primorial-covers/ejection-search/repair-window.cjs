'use strict';
function primeList(k){const ps=[];for(let t=2;ps.length<k;t++){let ok=true;for(const p of ps){if(p*p>t)break;if(t%p===0){ok=false;break}}if(ok)ps.push(t)}return ps}
function repairWindow(base, goal, seed, steps, samples=120,cut=1500,policy=0) {
 const ps=primeList(base.prime_count),k=ps.length;const residues=base.residues.slice(),n=goal+1;
 const count=new Uint8Array(n),owners=new Int32Array(n),priv=new Int32Array(k),gb=Array.from({length:7},()=>[]),pos=new Int32Array(k).fill(-1),group=new Int32Array(k).fill(-1);
 const holes=[],hi=new Int32Array(n).fill(-1);
 for(let j=0;j<k;j++)for(let t=residues[j];t<n;t+=ps[j]){count[t]++;owners[t]^=j}
 for(let t=0;t<n;t++){if(count[t]===0){hi[t]=holes.length;holes.push(t)}else if(count[t]===1)priv[owners[t]]++}
 function reg(j){if(j<cut)return;const b=Math.min(6,priv[j]),o=group[j];if(b===o)return;if(o>=0){const a=gb[o],last=a.pop();if(last!==j){a[pos[j]]=last;pos[last]=pos[j]}}group[j]=b;pos[j]=gb[b].length;gb[b].push(j)}
 for(let j=cut;j<k;j++)reg(j);
 let rng=seed>>>0;function next(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296}
 const tabu=new Int32Array(k);let best=holes.length, start=best,bestR=residues.slice(), bestAt=0;
 for(let it=1;it<=steps&&holes.length;it++){
  const h=holes[Math.floor(next()*holes.length)],candidates=gb[0].length?Math.min(56,samples):samples;
  let chosen=-1,bestSc=-1e10;
  for(let z=0;z<candidates;z++){
   let b=gb[0].length&&z<16?0:(z%7===0?2:z%13===0?3:1);
   if(!gb[b].length){b=gb.findIndex(x=>x.length);if(b<0)break}
   const j=gb[b][Math.floor(next()*gb[b].length)],p=ps[j],r=h%p,o=residues[j];
   let gain=-priv[j],potential=0,twos=0;
   for(let t=r;t<n;t+=p){if(!count[t])gain++;else if(count[t]===1){const other=owners[t];if(other>=cut){potential+=priv[other]===1?1:priv[other]===2?.34:.07;twos++}}}
   if(gain<=0||policy)for(let t=o;t<n;t+=p)if(count[t]===2){const other=owners[t]^j;if(other>=cut)potential-=priv[other]===0?1:priv[other]===1?.36:.08}
   const score=100*gain+(policy===1?1.7:policy===2?5:3)*potential+next()*2-(tabu[j]>it?9:0);
   if(score>bestSc){chosen=j;bestSc=score}
  }
  if(chosen<0)break;const j=chosen,p=ps[j],o=residues[j],r=h%p;tabu[j]=it+30;
  for(let t=o;t<n;t+=p){const old=count[t];owners[t]^=j;count[t]--;if(old===1){priv[j]--;hi[t]=holes.length;holes.push(t)}else if(old===2){priv[owners[t]]++;reg(owners[t])}}
  for(let t=r;t<n;t+=p){const old=count[t];if(old===0){const ix=hi[t],last=holes.pop();if(last!==t){holes[ix]=last;hi[last]=ix}hi[t]=-1;priv[j]++}else if(old===1){priv[owners[t]]--;reg(owners[t])}count[t]++;owners[t]^=j}
  residues[j]=r;reg(j);
  if(holes.length<best){best=holes.length;bestAt=it;bestR=residues.slice()}
 }
 const out={goal,start,best,bestAt,seed,steps,cut,samples,remaining:holes.length,rows:gb.map(x=>x.length)};if(best===0){let a=-1,b=n;const covered=t=>ps.some((p,i)=>((t%p+p)%p)===bestR[i]);while(covered(a))a--;while(covered(b))b++;
 const G=b-a,rs=bestR.map((r,i)=>((r-a)%ps[i]+ps[i])%ps[i]);const check=new Uint8Array(G+1);for(let j=0;j<k;j++){let p=ps[j];for(let t=rs[j];t<=G;t+=p)check[t]++}
 let bare=[];for(let t=0;t<=G;t++)if(!check[t])bare.push(t);
 if(bare.length!==2||bare[0]||bare[1]!==G)throw Error('false candidate');
 out.cert={prime_count:k,last_prime:ps.at(-1),gap:G,covered_interval:[1,G-1],residues:rs};out.gap=G;out.shift=[a,b]}
 else out.partial={prime_count:k,last_prime:ps.at(-1),gap:goal,residues:bestR};
 return out;
}
if (require.main===module) {const fs=require('node:fs');let base=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));for(const [seed,steps,samples,cut,policy] of [[27,3000,64,1450,0],[3403,18000,128,1150,0],[5517,45000,168,850,1]]) {const trial=repairWindow(base,763000,seed,steps,samples,cut,policy);base=trial.cert||trial.partial}if(base.gap!==763022)throw Error('replication');console.log(JSON.stringify(base));}

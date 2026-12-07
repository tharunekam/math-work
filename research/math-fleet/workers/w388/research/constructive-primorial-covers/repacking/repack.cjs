'use strict';
function rankRepack(rec, primes, prefix, goal, centre=0, seed=1){
  const k=rec.prime_count, m=k-prefix, old=rec.residues, G=rec.gap;
  const lo=(G-goal)/2+centre, hi=lo+goal;
  // Work on even coordinates, with enough buffer to find protected old survivors.
  const min=Math.floor((lo-300)/2)*2, max=Math.ceil((hi+300)/2)*2, xs=new Uint8Array((max-min)/2+1).fill(1);
  for(let j=1;j<prefix;j++){const p=primes[j]; let r=((old[j]-min)%p+p)%p;r=(r*(p+1)/2)%p;for(let t=r;t<xs.length;t+=p)xs[t]=0}
  const all=[];for(let t=0;t<xs.length;t++)if(xs[t])all.push(min+2*t);
  const inside=all.filter(n=>n>lo&&n<hi),a=all.filter(n=>n<=lo).at(-1),b=all.find(n=>n>=hi);
  if(a===undefined||b===undefined)return {why:'boundary',prefix,goal};
  const H=b-a,n=inside.length;if(n>3*m)return {why:'too many',prefix,goal,n,m,H};
  let rng=seed>>>0; const random=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296};
  const maxp=primes[k-1], head=new Int32Array(maxp),size=new Int32Array(maxp),next=new Int32Array(n),used=new Uint8Array(m),hit=new Uint8Array(n),options=[],degree=new Uint32Array(n);
  for(let j=0;j<m;j++){
    const p=primes[prefix+j], forbid=H%p, touched=[];
    for(let i=0;i<n;i++){const r=(inside[i]-a)%p;if(r===0||r===forbid)continue;if(size[r]===0)touched.push(r); next[i]=head[r];head[r]=i;size[r]++}
    for(const r of touched){if(size[r]>=2){const ids=[];let id=head[r];for(let t=0;t<size[r];t++){ids.push(id);degree[id]++;id=next[id]}options.push({j,r,ids,w:0,tie:random()})}size[r]=0}
  }
  for(const e of options)e.w=e.ids.reduce((v,i)=>v+1/Math.max(1,degree[i]),0);
  options.sort((a,b)=>b.ids.length-a.ids.length||b.w-a.w||a.tie-b.tie);
  const chosen = new Map();let unhit=n,free=m;
  for(let sizeLimit=5;sizeLimit>=2&&unhit>free;sizeLimit--){
    for(const e of options){if(used[e.j])continue;let gain=0;for(const id of e.ids)if(!hit[id])gain++;if(gain<sizeLimit)continue;
      chosen.set(e.j,e.r);used[e.j]=1;free--;for(const id of e.ids){if(!hit[id]){hit[id]=1;unhit--}}
      if(unhit<=free)break;
    }
  }
  const info={prefix,goal,seed,centre,H,n,m,options:options.length,chosen:chosen.size,unhit,free,a,b};
  if(unhit>free)return {why:'unmatched',...info};
  const values=[];for(let i=0;i<n;i++)if(!hit[i])values.push(inside[i]-a);
  const fresh=[];for(let j=0;j<m;j++)if(!used[j])fresh.push(j);
  while(values.length<fresh.length)values.push(null);
  const good=(h,j)=>h===null||h%primes[prefix+j]!==0&&(H-h)%primes[prefix+j]!==0;
  for(let i=0;i<fresh.length;i++){if(good(values[i],fresh[i]))continue;let ok=false;for(let t=0;t<fresh.length;t++)if(good(values[i],fresh[t])&&good(values[t],fresh[i])){[values[i],values[t]]=[values[t],values[i]];ok=true;break}if(!ok)return {why:'repair',...info}}
  for(let i=0;i<fresh.length;i++){const j=fresh[i],p=primes[prefix+j],h=values[i];chosen.set(j,h===null?(H%p===1?2:1):h%p)}
  const residues=old.slice(0,prefix).map((r,j)=>((r-a)%primes[j]+primes[j])%primes[j]);for(let j=0;j<m;j++)residues.push(chosen.get(j));
  const board=new Uint8Array(H+1);
  for(let j=0;j<k;j++){const p=primes[j],r=residues[j];if(r===0||H%p===r)throw Error('protected endpoint');for(let t=r;t<H;t+=p)board[t]=1}
  for(let t=1;t<H;t++)if(!board[t])throw Error('gap '+t);
  return {...info,verified:true,cert:{prime_count:k,last_prime:primes[k-1],gap:H,covered_interval:[1,H-1],residues}};
}
if (require.main===module) {
  const fs=require('node:fs'), args=process.argv.slice(2);
  const source=JSON.parse(fs.readFileSync(args[0],'utf8')).find(x=>x.prime_count===10070);
  const primes=[];
  for (let n=2;primes.length<source.prime_count;n++) {
    let prime=true;
    for (const p of primes) { if(p*p>n)break; if(n%p===0){prime=false;break;} }
    if (prime) primes.push(n);
  }
  const result=rankRepack(source,primes,7000,750000,0,1);
  if (!result.verified) throw Error('The stated interval did not pass.');
  console.log(JSON.stringify(result.cert));
}

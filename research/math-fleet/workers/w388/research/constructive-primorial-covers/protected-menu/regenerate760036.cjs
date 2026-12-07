'use strict';
/* Starting point: the certified 725,076 gap in the original canonical-residues.json.
 * Hold its first 6,200 classes fixed, and group remaining interior sites by row.
 * Local row moves minimize uncovered sites. Rebuild selected low-contribution
 * rows to recover the complete covering. Every result is checked as ordinary
 * integer congruences, independently of the search score.
 */
function rankRepack(rec, primes, prefix, goal, centre=0, seed=1, steps=2000){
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
  if(unhit>free){
    const map=new Int32Array(H+1),current=new Int32Array(m),hits=new Int16Array(n),cost=new Int32Array(n).fill(1),where=new Int32Array(n).fill(-1),bad=[];
    for(let v=0;v<n;v++)map[inside[v]-a]=v+1;
    const residueAllow=(r,p)=>r!==0 && r!==H%p;
    let last=[];
    for(let i=0;i<n;i++)if(!hit[i])last.push(i); 
    for(let j=0;j<m;j++){const p=primes[prefix+j];if(chosen.has(j)){current[j]=chosen.get(j);continue}let who=-1;for(let v=last.length-1;v>=0;v--){const h=last[v];if(residueAllow((inside[h]-a)%p,p)){who=h;last[v]=last.at(-1);last.pop();break}}current[j]=who<0?(H%p===1?2:1):(inside[who]-a)%p;}
    const upd=(j,r,change)=>{const p=primes[prefix+j];for(let t=r;t<H;t+=p){const v=map[t]-1;if(v<0)continue;const before=hits[v],after=before+change;hits[v]=after;if(before===0 && after===1 && where[v]>=0){const slot=where[v],end=bad.at(-1);bad[slot]=end;where[end]=slot;where[v]=-1;bad.pop()}if(after===0 && before===1){where[v]=bad.length;bad.push(v)}}};
    for(let j=0;j<m;j++)upd(j,current[j],1);for(let v=0;v<n;v++)if(!hits[v]){where[v]=bad.length;bad.push(v)}
    let cheapest=bad.length,at=0;let bestCurrent=Int32Array.from(current);info.initial_missing=cheapest; const tabu=new Int32Array(m).fill(-1);
    for(let turn=0;turn<steps&&bad.length;turn++){
      const picked=bad[Math.floor(random()*bad.length)],pos=inside[picked]-a;
      let score=-Infinity,win=-1,rd=-1;
      for(let j=0;j<m;j++){const p=primes[prefix+j],r=pos%p;if(!residueAllow(r,p))continue;
        let delta=0,secondary=0;
        for(let t=r;t<H;t+=p){const v=map[t]-1;if(v>=0){if(!hits[v])delta+=cost[v];else if(hits[v]===1)secondary++}}
        for(let t=current[j];t<H;t+=p){const v=map[t]-1;if(v>=0){if(hits[v]===1)delta-=cost[v];else if(hits[v]===2)secondary--}}
        const value=delta+(tabu[j]>turn?-0.48:0)+Math.max(-16,Math.min(16,secondary))*.004+random()*.15;
        if(value>score){score=value;win=j;rd=r}
      }
      if(win<0)break;
      upd(win,current[win],-1);current[win]=rd;upd(win,rd,1);tabu[win]=turn+5+Math.floor(7*random());
      if(bad.length<cheapest){cheapest=bad.length;at=turn;bestCurrent=Int32Array.from(current)}
      if((turn+1)%33===0 && turn-at>20){for(const v of bad)cost[v]++}
      info.steps=turn+1;
    }
    info.minimum_missing=cheapest;
    if(bad.length)return {why:'local residual',...info,partial_rows:Array.from(bestCurrent)};
    chosen.clear();for(let j=0;j<m;j++)chosen.set(j,current[j]);used.fill(1);hit.fill(1);
  }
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
function improveByRebuilding(rec, pp, trial, rounds, seed){
  const {prefix,a,b,H}=trial,k=rec.prime_count,m=k-prefix,pr=pp.slice(prefix,k),rows=Int32Array.from(trial.partial_rows);
  const old=new Uint8Array(H+1).fill(1);for(let j=0;j<prefix;j++){const p=pp[j],r=((rec.residues[j]-a)%p+p)%p;for(let x=r;x<=H;x+=p)old[x]=0}
  const sites=[];for(let x=1;x<H;x++)if(old[x])sites.push(x);const n=sites.length, idx=new Int32Array(H+1);for(let i=0;i<n;i++)idx[sites[i]]=i+1;
  let rng=seed>>>0;const rnum=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296};
  const countCoverage=(choice)=>{const counts=new Int16Array(n);for(let j=0;j<m;j++){const p=pr[j],r=choice[j];for(let t=r;t<H;t+=p){const v=idx[t]-1;if(v>=0)counts[v]++}}return counts};
  const missing=(count)=>{let z=0;for(let i=0;i<n;i++)if(count[i]===0)z++;return z};
  let best=Int32Array.from(rows),score=missing(countCoverage(rows)),working=Int32Array.from(rows),workScore=score,history=[score];
  for(let pass=0;pass<rounds&&score>0;pass++){
    const cov=countCoverage(working),vac=[],left=Int32Array.from(working);
    const curve=pass%8;
    const prob1=[1,.75,.9,.85,1,.75,.6,.8][curve],prob2=[.20,.35,.50,.70,.08,.75,.12,.45][curve],prob3=[.04,.08,.07,.13,.01,.13,.03,.17][curve],prob4=[0,.015,.03,.04,0,.05,.005,.08][curve];
    for(let j=0;j<m;j++){
      let unique=0;for(let t=working[j];t<H;t+=pr[j]){let v=idx[t]-1;if(v>=0&&cov[v]===1)unique++}
      const keep=rnum()>(unique<=1?prob1:unique===2?prob2:unique===3?prob3:prob4);
      if(!keep)vac.push(j);
    }
    for(const j of vac)for(let x=working[j];x<H;x+=pr[j]){const v=idx[x]-1;if(v>=0)cov[v]--}
    const un=[];for(let v=0;v<n;v++)if(!cov[v])un.push(v);
    const heads=new Int32Array(pr.at(-1)),sizes=new Int32Array(pr.at(-1)),next=new Int32Array(n),degrees=new Uint32Array(n),rowdeg=new Uint32Array(m),opts=[];
    for(const j of vac){
      const p=pr[j],forbid=H%p,touched=[];
      for(const v of un){const r=sites[v]%p;if(!r||r===forbid)continue;if(!sizes[r])touched.push(r);next[v]=heads[r];heads[r]=v;sizes[r]++}
      for(const r of touched){if(sizes[r]>1){const ids=[];let v=heads[r];for(let t=0;t<sizes[r];t++){ids.push(v);degrees[v]++;v=next[v]}rowdeg[j]++;opts.push({j,r,ids,key:0,tie:rnum()})}sizes[r]=0}
    }
    const rowWeight=curve%2?0.5:0;for(const e of opts)e.key=e.ids.reduce((s,v)=>s+1/Math.max(1,degrees[v]),0)+rowWeight/Math.max(1,rowdeg[e.j]);
    opts.sort((x,y)=>y.ids.length-x.ids.length||y.key-x.key||x.tie-y.tie);
    const used=new Uint8Array(m);let nh=un.length,free=vac.length;
    for(let l=6;l>=2 && nh>free;l--){for(const e of opts){if(used[e.j])continue;let gain=0;for(const v of e.ids)if(!cov[v])gain++;if(gain<l)continue;left[e.j]=e.r;used[e.j]=1;free--;for(const v of e.ids){if(!cov[v])nh--;cov[v]++}if(nh<=free)break}}
    const remaining=un.filter(v=>!cov[v]);for(let t=remaining.length-1;t>0;t--){const j=Math.floor(rnum()*(t+1));[remaining[t],remaining[j]]=[remaining[j],remaining[t]]}
    for(const j of vac)if(!used[j]){const p=pr[j];let selected=-1;for(let t=remaining.length-1;t>=0;t--){const v=remaining[t],d=sites[v]%p;if(d!==0&&d!==H%p){selected=d;remaining[t]=remaining.at(-1);remaining.pop();break}}left[j]=selected<0?(H%p===1?2:1):selected;}
    const actual=missing(countCoverage(left));
    if(actual<score){score=actual;best=Int32Array.from(left);history.push(score)}
    if(actual<=workScore+3 && (actual<=workScore||rnum()<.15)){working=left;workScore=actual}
    if(pass%8===7){working=Int32Array.from(best);workScore=score}
  }
  const result={prefix,a,b,H,minimum_missing:score,history,partial_rows:Array.from(best)};
  if(score===0){const residues=rec.residues.slice(0,prefix).map((r,j)=>((r-a)%pp[j]+pp[j])%pp[j]).concat(Array.from(best));result.cert={prime_count:k,last_prime:pp[k-1],gap:H,covered_interval:[1,H-1],residues}}
  return result;
}
function checkOrdinary(rec,pp){
 const G=rec.gap, owner=new Uint32Array(G+1),rows=new Map();
 if(rec.residues.length!==pp.length||rec.last_prime!==pp.at(-1)||rec.covered_interval[0]!==1||rec.covered_interval[1]!==G-1)throw Error('vector shape');
 for(let j=pp.length-1;j>=0;j--){const p=pp[j],r=rec.residues[j];if(!Number.isInteger(r)||r<=0||r>=p||G%p===r)throw Error('boundary residue');rows.set(p,r);for(let t=r;t<G;t+=p)owner[t]=p}
 const body=new Uint8Array(4*(G-1));for(let t=1;t<G;t++){const p=owner[t];if(p===0||t%p!==rows.get(p))throw Error('interior site '+t);const j=4*(t-1);body[j]=p&255;body[j+1]=p>>8&255;body[j+2]=p>>16&255;body[j+3]=p>>>24;}return body;
}
function firstPrimes(k) {
  const primes=[];
  for(let n=2;primes.length<k;n++){
    let prime=true;
    for(const p of primes){if(p*p>n)break;if(n%p===0){prime=false;break}}
    if(prime)primes.push(n);
  }
  return primes;
}
if(require.main===module){
  const fs=require('node:fs'), crypto=require('node:crypto');
  const rows=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
  const original=rows.find(row=>row.prime_count===10070);
  const primes=firstPrimes(original.prime_count);
  const initial=rankRepack(original,primes,6200,760000,0,19,1000);
  const result=initial.cert?initial:improveByRebuilding(original,primes,initial,80,17);
  if(!result.cert)throw Error('The constructive search did not finish.');
  const owners=checkOrdinary(result.cert,primes);
  const digest=crypto.createHash('sha256').update(owners).digest('hex');
  if(digest!=='d96bf2b901e56d9e3b6aa763db1d9d25bce3e0c52aef38f9881ce40a5c90e1ae')throw Error('The independently reconstructed owners differ.');
  process.stdout.write(JSON.stringify(result.cert)+'\n');
}

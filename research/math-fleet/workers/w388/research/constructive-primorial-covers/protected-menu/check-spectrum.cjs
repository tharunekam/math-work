'use strict';
const fs=require('node:fs'), crypto=require('node:crypto');
function primesThrough(x){
  const crossed=new Uint8Array(x+1),primes=[];
  for(let p=2;p<=x;p++)if(!crossed[p]){
    primes.push(p);
    for(let q=p*p;q<=x;q+=p)crossed[q]=1;
  }
  return primes;
}
function auditedMenu(rec, pp, width, offset, cut) {
  const L=width,k=pp.length,rows=rec.residues.map((r,j)=>((r-offset)%pp[j]+pp[j])%pp[j]);
  const counts=new Uint16Array(L+1),early=new Uint8Array(L+1);
  for(let j=0;j<k;j++){const p=pp[j];for(let x=rows[j];x<=L;x+=p){counts[x]++;if(j<cut)early[x]=1}}
  const removed=new Uint8Array(k),free=[];
  for(let j=k-1;j>=cut;j--){let ok=true;let p=pp[j];for(let x=rows[j];x<=L;x+=p)if(counts[x]===1){ok=false;break}if(ok){removed[j]=1;free.push(j);for(let x=rows[j];x<=L;x+=p)counts[x]--}}
  // Original full certificate spares 0,G only; any such uncovered site inside this domain is tracked.
  let baseline=0;for(let x=0;x<=L;x++)if(!counts[x])baseline++;
  const weight=new Int32Array(L+1),owners=new Array(L+1),groups=new Array(k),bare=[];let maxCosts=0; for(let x=0;x<=L;x++)if(!counts[x])bare.push(x);
  for(let j=cut;j<k;j++){if(removed[j])continue;const p=pp[j],u=[];for(let x=rows[j];x<=L;x+=p)if(!early[x])u.push(x);groups[j]=u;for(const x of u){weight[x]+=u.length-2;if(!owners[x])owners[x]=[];owners[x].push(j);}maxCosts=Math.max(maxCosts,u.length)}
  const m=free.length,q=free.length?pp[free.at(-1)]:0,sites=[];let maxCost=0;
  for(let x=0;x<=L;x++)if(!early[x]&&2*weight[x]+baseline<=m-2){sites.push(x);maxCost=Math.max(maxCost,weight[x])}
  return {width:L,offset,cut,smallest_retained_suffix_prime:pp[cut],reserve_count:m,lowest_reserve_prime:q,baseline_uncovered:baseline,eligible:sites.length,max_cost:maxCost,max_row_stock:maxCosts,hall_ok:pp[cut]*pp[cut]>L,sites,free,owners,groups,bare};
}
function patchPair(menu,pp,a,b) {
  const J=Array.from(new Set([...(menu.owners[a]||[]),...(menu.owners[b]||[])]));
  const dropped=new Set(J), labels=menu.free.concat(J), exposed=new Set();
  for(const x of menu.bare)if(a<x&&x<b)exposed.add(x);
  for(const j of J)for(const x of menu.groups[j]){
    if(a<x&&x<b&&menu.owners[x].every(q=>dropped.has(q)))exposed.add(x);
  }
  if(exposed.size>labels.length-2)throw Error('exceeds protected reserve');
  const patched=[],used=new Set();
  for(const x of exposed){
    let found=false;
    for(const j of labels){const p=pp[j];if(used.has(j)||(x-a)%p===0||(b-x)%p===0)continue;patched.push([j,x%p]);used.add(j);found=true;break}
    if(!found)throw Error('pair repair failed');
  }
  return patched;
}
function replayMenu(rec, pp, patchPair, auditedMenu){
 const H=rec.gap,flags=new Uint8Array(H/2+1),stageAt=new Uint16Array(flags.length),startAt=new Uint32Array(flags.length),stages=[];
 for(const pad of [4000,12000,9000,6000,3000,2500,2000,1600,1200,1000,800,600,400,200,2])
   for(const fraction of [0,.25,.5,.75,1])for(const cut of [2250,4000,6500])
     stages.push([H-pad,Math.floor(pad*fraction/2)*2,cut]);
 let first=1,count=0,max=0,patchCount=0,peak=0;const results=[];
 for(const [stage,[L,offset,cut]]of stages.entries()){
   if(L<2*first)continue;
   const menu=auditedMenu(rec,pp,L,offset,cut);if(!menu.hall_ok||!menu.sites.length)continue;
   const sites=menu.sites,threshold=2*first;let lower=0,gain=0,localPatches=0;
   for(let i=0;i<sites.length;i++){
     const a=sites[i];lower=Math.max(lower,i+1);
     while(lower<sites.length&&sites[lower]-a<threshold)lower++;
     for(let j=lower;j<sites.length;j++){
       const b=sites[j],d=(b-a)/2;if(flags[d])continue;
       const replacements=patchPair(menu,pp,a,b);
       localPatches+=replacements.length;peak=Math.max(peak,replacements.length);
       flags[d]=1;stageAt[d]=stage+1;startAt[d]=a;gain++;count++;max=Math.max(max,d);
     }
   }
   while(flags[first])first++;
   if(gain){patchCount+=localPatches;results.push({stage,L,off:offset,cut,reserve:menu.reserve_count,
       eligible:sites.length,verified:gain,distinct:count,first:2*first,max:2*max,assigned_repairs:localPatches})}
 }
 const raw=new Uint8Array(flags.length*6);
 for(let d=0;d<flags.length;d++){
   const a=startAt[d],s=stageAt[d],j=6*d;raw[j]=s&255;raw[j+1]=s>>>8;
   raw[j+2]=a&255;raw[j+3]=(a>>>8)&255;raw[j+4]=(a>>>16)&255;raw[j+5]=a>>>24;
 }
 return {raw,flags,lower:2*first,count,max:2*max,assignments:patchCount,peak,results};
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

if(require.main===module){
 const rec=JSON.parse(fs.readFileSync(process.argv[2],'utf8')),primes=primesThrough(rec.last_prime);
 if(primes.length!==rec.prime_count)throw Error('wrong prime count');
 const result=replayMenu(rec,primes,patchPair,auditedMenu);
 const digest=crypto.createHash('sha256').update(result.raw).digest('hex');
 if(digest!=='27f4a170538ea19ef19f75976750509f4c23703d5daa4faf7adf977ca0b9fd98')throw Error('wrong full witness digest');
 if(result.lower!==757472||result.count!==379223||result.max!==759164||result.assignments!==648512)throw Error('wrong menu statistics');
 const patches=JSON.parse(fs.readFileSync(process.argv[3],'utf8')),witnesses={};
 for(const [d,a,patch] of patches){if(witnesses[d])throw Error('duplicate tail');witnesses[d]={a,b:a+d,patch};}
 const separate=verifyTail(rec,primes,witnesses,500);
 if(separate.verified!==1130||separate.assigned_rows!==5092)throw Error('wrong independent tail');
 for(const [d]of patches)result.flags[d/2]=1;
 let missing=1;while(result.flags[missing])missing++;
 let card=0,highest=0;for(let i=1;i<result.flags.length;i++)if(result.flags[i]){card++;highest=i;}
 const second=JSON.parse(fs.readFileSync(process.argv[4],'utf8')),more=JSON.parse(fs.readFileSync(process.argv[5],'utf8'));
 const other={};for(const [d,a,patch]of more){if(other[d])throw Error('duplicate secondary tail');other[d]={a,b:a+d,patch};}
 const extra=verifyTail(second,primes,other,700);
 const union=new Set();for(let pos=1;pos<result.flags.length;pos++)if(result.flags[pos])union.add(2*pos);
 for(const [d] of more)union.add(d);
 let allFirst=2;while(union.has(allFirst))allFirst+=2;
 if(extra.verified!==242||allFirst!==759446||union.size!==380107)throw Error('secondary tail disagreement');
 const chainRows=JSON.parse(fs.readFileSync(process.argv[6],'utf8'));
 for(const [d] of chainRows){if(union.has(d))throw Error('duplicate later gap');union.add(d);}
 let chainFirst=2;while(union.has(chainFirst))chainFirst+=2;
 if(chainFirst!==760336||union.size!==380334)throw Error('combined finite spectrum differs');
 console.log(JSON.stringify({final_combined_count:union.size,final_first_uncertified:chainFirst,new_base_direct:extra,two_source_union_count:380107,two_source_union_first_uncertified:allFirst,signed_menu_lengths:result.count,first_uncertified_even_after_signed_menu:result.lower,
     direct_tail_witnesses:separate,combined_count:card,first_uncertified_even:2*missing,
     largest_certified:2*highest,witness_SHA256:digest},null,2));
}

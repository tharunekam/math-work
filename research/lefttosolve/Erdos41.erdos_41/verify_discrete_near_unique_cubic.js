// Node 18+. Exact finite replays for DiscreteNearUniqueCubicSidon.md.
// All global counts below are over the entire stated finite parent.
"use strict";
function insist(b,m){if(!b)throw Error(m);}
function pop(n){let c=0;while(n){n&=n-1;++c;}return c;}
function addBucket(m,k,x){if(!m.has(k))m.set(k,[]);m.get(k).push(x);}
function sidonData(values){
  const pairs=new Map(),bad=[];
  for(let i=0;i<values.length;++i)for(let j=0;j<=i;++j){
    const d=values[i]+values[j];
    if(pairs.has(d))for(const other of pairs.get(d))bad.push({mask:(1<<i)|(1<<j)|other,
      max:Math.max(i,31-Math.clz32(other))});
    addBucket(pairs,d,(1<<i)|(1<<j));
  }return bad;
}
function allRepresentations(values){
  const plus=new Map(),signed=new Map();
  for(let i=0;i<values.length;++i)for(let j=0;j<=i;++j){
    for(let h=0;h<=j;++h){
      addBucket(plus,values[i]+values[j]+values[h],{mask:(1<<i)|(1<<j)|(1<<h)});
    }
    for(let h=0;h<values.length;++h)if(h!==i&&h!==j){
      addBucket(signed,values[i]+values[j]-values[h],
        {mask:(1<<i)|(1<<j)|(1<<h),p:(1<<i)|(1<<j),n:1<<h});
    }
  }
  return {plus,signed};
}
function records(data,bound){
  const list=[],counts=[0,0,0,0];
  for(const [kind,groups] of Object.entries(data))for(const xs of groups.values())
    for(const a of xs)if(pop(a.mask)===3&&(a.mask&~bound)===0)for(const b of xs){
      if(a===b)continue;
      if(kind==="plus"?(a.mask&b.mask):((a.p&b.p)||(a.n&b.n)))continue;
      const extra=pop(b.mask&~a.mask),u=a.mask|b.mask;
      list.push(u);++counts[extra];
    }
  let mixed=0;
  for(const [first,second] of [[data.plus,data.signed],[data.signed,data.plus]])
    for(const [target,xs] of first)for(const a of xs)if(pop(a.mask)===3&&(a.mask&~bound)===0)
      for(const b of second.get(target)||[]){list.push(a.mask|b.mask);++mixed;}
  return {list,counts,mixed};
}
function retained(count,mask,bad){
  let erased=0,z=0;
  for(const e of bad)if((e.mask&mask)===e.mask){erased|=1<<e.max;++z;}
  return {out:mask&~erased,z};
}
function trueChecks(rep,mask,bound,checkMatching){
  let bad=0,total=0,globalLate=0,matchingFamilies=0;
  for(const [k,groups] of Object.entries(rep))for(const candidates of groups.values()){
    const xs=candidates.filter(a=>(a.mask&mask)===a.mask);
    if(!xs.length)continue;
    for(const a of xs){
      if(pop(a.mask)!==3||(a.mask&~bound))continue;
      ++total;
      if(xs.length>1){++bad;if(xs.some(b=>b.mask&~bound))++globalLate;}
    }
    if(checkMatching&&xs.length>1){
      let degrees=new Map();
      for(const a of xs)for(let m=a.mask;m;m&=m-1){
        const bit=m&-m;degrees.set(bit,(degrees.get(bit)||0)+1);
      }
      insist(Math.max(...degrees.values())<=(k==="plus"?1:2),"role incidence");
      if(k==="signed"){
        function best(i,used){
          if(i===xs.length)return 0;
          const skip=best(i+1,used);
          return (used&xs[i].mask)?skip:Math.max(skip,1+best(i+1,used|xs[i].mask));
        }
        insist(3*best(0,0)>=xs.length,"one-third packing");++matchingFamilies;
      }
    }
  }
  for(const [first,second] of [[rep.plus,rep.signed],[rep.signed,rep.plus]])
    for(const [target,xs] of first){
      const rivals=(second.get(target)||[]).filter(b=>(b.mask&mask)===b.mask);
      if(rivals.length)for(const a of xs)if(pop(a.mask)===3&&(a.mask&mask)===a.mask&&!(a.mask&~bound)){
        ++bad;if(rivals.some(b=>b.mask&~bound))++globalLate;
      }
    }
  return {bad,total,globalLate,matchingFamilies};
}
function exhaustive(){
  const values=[1,2,3,4,6,7,10,13,16,19,25], n=values.length;
  const bound=(1<<7)-1, defects=sidonData(values), rep=allRepresentations(values);
  const {list,counts,mixed}=records(rep,bound);
  const probs=values.map((_,i)=>i%3===0?2:1); // probabilities probs[i]/4
  const denominator=4**n;let weightSum=0,mean=0,square=0,bads=0,late=0,families=0;
  for(let mask=0;mask<1<<n;++mask){
    const {out}=retained(n,mask,defects);
    insist(defects.every(e=>(e.mask&out)!==e.mask),"purging all Sidon defects");
    for(let j=1;j<=n;++j){
      const cutoff=(1<<j)-1;
      const local=retained(n,mask&cutoff,defects);
      insist((out&cutoff)===local.out&&pop(mask&cutoff)-pop(out&cutoff)<=local.z,
        "prefix-safe deletion");
    }
    const y=list.reduce((s,u)=>s+Number((u&mask)===u),0);
    const tr=trueChecks(rep,out,bound,true);
    insist(tr.bad<=y,"true global collisions escaped pattern counting");
    bads+=tr.bad;late+=tr.globalLate;families+=tr.matchingFamilies;
    let w=1;for(let j=0;j<n;++j)w*=mask&(1<<j)?probs[j]:(4-probs[j]);
    weightSum+=w;mean+=w*y;square+=w*y*y;
  }
  const pmask=m=>probs.reduce((p,k,i)=>p*((m>>i)&1?k/4:1),1);
  const freq=new Map();for(const m of list)freq.set(m,(freq.get(m)||0)+1);
  let analyticMean=0,analyticVariance=0;
  for(const [m,f] of freq){
    analyticMean+=f*pmask(m);
    for(const [l,h] of freq)if(m&l)analyticVariance+=f*h*(pmask(m|l)-pmask(m)*pmask(l));
  }
  insist(weightSum===denominator&&analyticMean===mean/denominator,"moment identity");
  insist(Math.abs(analyticVariance-(square/denominator-analyticMean**2))<1e-8,"variance identity");
  return {sampleMasks:1<<n,rawSidonCollisionRecords:defects.length,
    sameSignClassPatternsByNewSites:counts,crossFamilyPatterns:mixed,patternOccurrencesInPurgedRows:bads,
    affectedByCompetitorPastPrefix:late,signedMatchingFamilies:families,
    exactExpectation:analyticMean,variance:analyticVariance};
}
function growing(){
  let seed=3915;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;
    return Math.floor(seed/4294967296*n);};
  const Q=4096, classes=new Map();
  let source=[];
  for(let level=0;level<=3;++level){
    const found=new Set();
    for(let j=0;j<1+level*11;++j){
      let pos=0,prefix="";
      for(let a=0;a<level;++a){
        if(!classes.has(prefix))classes.set(prefix,rand(16));
        const digit=classes.get(prefix)+16*rand(256);
        pos=Q*pos+digit;prefix+="/"+digit;
      }
      found.add(3*Q**level+pos);
    }
    source.push(...found);
  }
  source.sort((a,b)=>a-b);
  const buckets=new Map(),removed=new Set();
  for(let i=0;i<source.length;++i)for(let j=0;j<=i;++j){
    const sum=source[i]+source[j];if(buckets.has(sum))removed.add(i);buckets.set(sum,true);
  }
  const values=source.filter((_,i)=>!removed.has(i));
  const pairs=new Set(),sums=new Map(),signed=new Map();
  for(let i=0;i<values.length;++i)for(let j=0;j<=i;++j){
    const s=values[i]+values[j];insist(!pairs.has(s),"integer shell Sidon");pairs.add(s);
    for(let h=0;h<=j;++h){const t=s+values[h];sums.set(t,1+(sums.get(t)||0));}
    for(let h=0;h<values.length;++h)if(h!==i&&h!==j){
      const t=s-values[h];signed.set(t,1+(signed.get(t)||0));
    }
  }
  const stats=g=>{
    let max=0,total=0,unique=0;for(const r of g.values()){
      max=Math.max(max,r);total+=r;unique+=Number(r===1);
    }return {totalRepresentations:total,globallyUnique:unique,maxMultiplicity:max};
  };
  return {rawSites:source.length,retainedSites:values.length,ordinary:stats(sums),properSigned:stats(signed)};
}
function run(){
  const witness=[5,37,100,937,968,1095], w=allRepresentations(witness).signed.get(1000);
  insist(!sidonData(witness).length && w.length===3 && w.every((a,i)=>w.every((b,j)=>i===j||!!(a.mask&b.mask))),
    "sharp signed intersection triangle");
  return {exhaustive:exhaustive(),integerShellReplay:growing(),sharpSignedMatching:{target:1000,sites:witness,maximumMatching:1,representations:3}};
}
console.log(JSON.stringify(run(),null,2));
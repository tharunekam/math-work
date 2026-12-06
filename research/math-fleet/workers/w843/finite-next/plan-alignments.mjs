import {readFileSync} from 'node:fs';

function alignmentPlan(cutoff, length, primes) {
  const mod=(x,p)=>((x%p)+p)%p;
  const labels=Array.from({length:15},(_,i)=>""+Math.floor(i/5)+(i%5));
  const fixed=label=>[[2,0],[3,Number(label[0])],[5,Number(label[1])]];
  const live=label=>Array.from({length},(_,i)=>i+1).filter(n=>fixed(label).every(([p,r])=>n%p!==r));
  const edges=[];
  for (const source of labels) {
    const sites=live(source);
    for (const sign of [1,-1]) {
      const low=sign===1?1-sites[0]:1+sites.at(-1);
      const high=sign===1?length-sites.at(-1):length+sites[0];
      for(let shift=low;shift<=high;shift++){
        const targetProfile=fixed(source).map(([p,r])=>mod(sign*r+shift,p));
        if(targetProfile[0]!==0)continue;
        const target=""+targetProfile[1]+targetProfile[2];
        if(source===target)continue;
        const targetSites=new Set(live(target));
        let checks=0;
        for(const n of sites){
          const image=sign*n+shift;
          if(!targetSites.has(image))throw Error("site transport outside target");
          for(const p of primes) {if(mod(sign*(image%p-shift),p)!==n%p)throw Error("residue mismatch");checks++;}
        }
        edges.push({source,target,sign,shift,checks});
      }
    }
  }
  function bits(n){let k=0;for(;n;n&=n-1)k++;return k;}
  const all=(1<<labels.length)-1;
  const covers=labels.map((v,i)=>edges.filter(e=>e.source===v).reduce((k,e)=>k|(1<<labels.indexOf(e.target)),1<<i));
  let best=all;
  for(let mask=1;mask<all;mask++){
    if(bits(mask)>=bits(best))continue;
    let got=0;for(let i=0;i<labels.length;i++)if(mask&(1<<i))got|=covers[i];
    if(got===all)best=mask;
  }
  const representatives=labels.filter((_,i)=>best&(1<<i));
  const translations=labels.filter(k=>!representatives.includes(k)).map(k=>edges.find(e=>e.target===k&&representatives.includes(e.source)));
  return {cutoff,length,representatives,translations,profiles:15,all_candidate_alignments:edges.length,verified_residue_identities:translations.reduce((s,v)=>s+v.checks,0)};
}

const witness=JSON.parse(readFileSync(process.argv[2],"utf8"));
console.log(JSON.stringify(alignmentPlan(witness.cutoff,witness.length+1,witness.primes), null, 2));

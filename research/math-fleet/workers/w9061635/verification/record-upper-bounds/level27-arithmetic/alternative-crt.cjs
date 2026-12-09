"use strict";
function makePrefixSearch(level,upper,earlyCount) {
  const top=BigInt(upper), cap=top*(top+1n), list=[];
  for(let p=2;p<=40000;p++){let pr=true;for(const q of list){if(q*q>p)break;if(p%q===0){pr=false;break;}}if(pr)list.push(p);}
  const first=list.slice(0,earlyCount),primes=list.map(BigInt),end=first.length;
  const tail=primes.slice(earlyCount);
  const minima=tail.map((_,i)=>{let row=[1n];for(let j=i;j<tail.length&&j<i+level;j++)row.push(row.at(-1)*tail[j]);return row});
  const prefixes=[1n];for(const p of first)prefixes.push(prefixes.at(-1)*BigInt(p));
  const patterns=[];
  for(let s=1;s<=end;s++){
    const missing=Math.max(0,level-s),tailFloor=minima[0][missing], bound=cap/tailFloor;
    function fill(i,k,d,mask){
      if(k===0){patterns.push({s,mask,d,tailFloor});return;}
      for(let j=i;j+k<=end;j++){
        if(d*prefixes[j+k]>bound*prefixes[j])break;
        fill(j+1,k-1,d*BigInt(first[j]),mask+2**j);
      }
    }
    if(prefixes[s]<=bound)fill(1,s-1,2n,1);
  }
  function isqrt(value){const g=BigInt(Math.floor(Math.sqrt(Number(value))));let x=(g+value/g)/2n+1n;for(;;){let y=(x+value/x)/2n;if(y>=x)break;x=y;}return x;}
  function sortedSums(entries,d){
    let sorted=[0n];
    for(const c of entries){
      const cut=d-c, n=sorted.length;let cutIndex=0;
      while(cutIndex<n&&sorted[cutIndex]<cut)cutIndex++;
      const shifted=new Array(n);
      let pos=0;for(let i=cutIndex;i<n;i++)shifted[pos++]=sorted[i]-cut;
      for(let i=0;i<cutIndex;i++)shifted[pos++]=sorted[i]+c;
      const merged=new Array(2*n);let a=0,b=0;
      for(let i=0;i<2*n;i++){
        if(b===n||(a<n&&sorted[a]<shifted[b]))merged[i]=sorted[a++];
        else merged[i]=shifted[b++];
      }sorted=merged;
    }return sorted;
  }
  function run(start,stop){
    let unfiltered=0, exactPatterns=0, earlyDivisions=0, residualTests=0, halfEntries=0;
    const potential=[], unresolved=[];
    for(let ind=start;ind<Math.min(stop,patterns.length);ind++){
      const {s,mask,d,tailFloor}=patterns[ind];
      const sel=[],omit=[],entries=[];
      for(let i=0;i<end;i++){
        let p=primes[i];if(Math.floor(mask/2**i)%2===0){omit.push(p);continue;}
        sel.push(p);const partial=d/p, residue=partial%p;let a=1n;
        while(residue*a%p!==1n)a++;
        const c=d-partial*a;
        if(c<0n || c>=d || (c+1n)%p!==0n)throw Error("incorrect negative idempotent");
        entries.push(c);
      }
      if(d<=top)throw Error("This search requires all classified CRT moduli larger than the index endpoint");
      const req=d*tailFloor,root=isqrt(4n*req+1n);let low=(root-1n)/2n;
      if(low*(low+1n)<req)low++;
      if(low*(low+1n)<req || (low>0n && (low-1n)*low>=req))throw Error("incorrect lower pronic bracket");
      if(low>top)continue;
      const half=Math.floor(entries.length/2),left=sortedSums(entries.slice(0,half),d),right=sortedSums(entries.slice(half),d);halfEntries+=left.length+right.length;
      function assess(m){
        unfiltered++;
        for(const p of omit)if(m%p===0n||(m+1n)%p===0n)return;
        exactPatterns++;
        let rem=m*(m+1n);
        for(const p of sel){if(rem%p!==0n)throw Error("CRT coordinate lost");do{rem/=p;earlyDivisions++;}while(rem%p===0n);}
        let need=level-s;const known=[];
        for(let j=0;j<tail.length;j++){
          if(need<=0){potential.push({m:String(m),s,mask,known,remaining:String(rem),need});return;}
          if(j+need>tail.length)break;
          if(rem<minima[j][need])return;
          if(need===1 && rem>1n){potential.push({m:String(m),s,mask,known,remaining:String(rem),need});return;}
          residualTests++;
          const q=tail[j];if(rem%q!==0n)continue;
          known.push(String(q));need--;do {rem/=q;}while(rem%q===0n);
        }
        unresolved.push({m:String(m),s,mask,known,remaining:String(rem),need});
      }
      for(const shift of [0n,d]){
        let a=0,b=0;
        for(let i=left.length-1;i>=0;i--){
          const base=left[i],lo=low+shift-base,hi=top+shift-base;
          while(a<right.length&&right[a]<lo)a++;
          if(b<a)b=a;
          while(b<right.length&&right[b]<=hi)b++;
          for(let j=a;j<b;j++)assess(base+right[j]-shift);
        }
      }
    }
    return {level,upper:String(top),first_prime_count:earlyCount,total_patterns:patterns.length,start,stop:Math.min(stop,patterns.length),unfiltered,exactPatterns,earlyDivisions,residualTests,halfEntries,potential,unresolved};
  }
  return {run,patterns};
}

if(require.main===module){const [lev="27",upper="1891859025782808017649",size="26",first="0",last]=process.argv.slice(2);const search=makePrefixSearch(Number(lev),upper,Number(size));const start=Date.now();const row=search.run(Number(first),last===undefined?search.patterns.length:Number(last));row.milliseconds=Date.now()-start;console.log(JSON.stringify(row,null,2));}
module.exports={makePrefixSearch};

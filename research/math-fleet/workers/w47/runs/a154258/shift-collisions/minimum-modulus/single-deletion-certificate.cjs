// Reweight tight capacity leaves for each one-position deletion. Existing tree and label constraints retained.
const fs=require('fs');
const audit=function(profiles,cert){
 const N=profiles.N, W=Math.ceil(N/16),pop=new Uint8Array(65536);for(let i=1;i<65536;i++)pop[i]=pop[i>>1]+(i&1);
 const data=profiles.options.map(o=>{const m=BigInt("0x"+o.m);return {label:o.label,mask:m,words:Array.from({length:W},(_,i)=>Number((m>>BigInt(16*i))&65535n))}});
 const bits=Array.from({length:N},(_,i)=>1n<<BigInt(i)),full=(1n<<BigInt(N))-1n;
 const fail=Array(N).fill(0), checked=Array(N).fill(0);let tight=0,reweighted=0,baseImproved=0,capacityComparisons=0;
 function top(maxima,k){let remaining=k,total=0;for(let j=maxima.length-1;j>2&&remaining>0;j--){const count=Math.min(remaining,maxima[j]);total+=count*j;remaining-=count}return total+remaining*2}
 function visit(i,u,k,allowed){const node=cert.nodes[i];if(node.kind==="branch"){
   const x=data[node.choice];visit(node.included,u&~x.mask,k-1,allowed.filter(j=>data[j].label!==x.label));visit(node.excluded,u,k,allowed.filter(j=>j!==node.choice));return}
   if(node.remaining-node.bound!==1)return;
   tight++;const uw=Array.from({length:W},(_,i)=>Number((u>>BigInt(16*i))&65535n));const best=new Map();
   for(const j of allowed){const x=data[j];let n=0;for(let w=0;w<W;w++)n+=pop[x.words[w]&uw[w]];capacityComparisons++;
     if(n<=2)continue;const prev=best.get(x.label);
     if(!prev||n>prev.n)best.set(x.label,{n,all:x.mask&u});else if(n===prev.n)prev.all&=x.mask;
   }
   const hist=new Int32Array(N+1);for(const x of best.values())hist[x.n]++;
   const bound=top(hist,k);if(bound>node.bound)throw Error("reweighted capacity exceeds original");
   if(bound<node.bound)baseImproved++;
   for(let j=0;j<N;j++){if(!(u&bits[j]))continue;checked[j]++;
     const h=hist.slice();for(const x of best.values())if(x.all&bits[j]){h[x.n]--;h[x.n-1]++}
     const newBound=top(h,k);reweighted++;if(newBound>=node.remaining-1)fail[j]++;
   }
 }
 visit(cert.root,full,cert.budget,data.map((_,i)=>i));
 const safe=fail.map((n,i)=>n===0?i:-1).filter(i=>i!==-1);
 return {tight_leaves:tight,capacity_comparisons:capacityComparisons,reweighted_leaf_deletions:reweighted,base_tight_leaves_with_improved_bound:baseImproved,safe_count:safe.length,safe_indices:safe,failed_indices:fail.map((n,i)=>[i,n]).filter(x=>x[1]>0),checked_counts:checked};
};
console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2]||'ten-factor-profiles.json','utf8')),JSON.parse(fs.readFileSync(process.argv[3]||'ten-factor-certificate.json','utf8'))),null,2));

export function boundaryWindow(W,H,labels,lowCount,options={}) {
 if(lowCount>32)throw Error("ternary prefix exceeds exact Number range");const n=labels.length,X=labels[lowCount]-1;if(lowCount>=n||X>=W)throw Error("threshold");const bit=i=>1n<<BigInt(i),high=labels.slice(lowCount),fb=(l,x)=>l>>BigInt(x)&1n;
 const rects=labels.map(k=>[[k,k+1],[k+1,k]]),normalMask=(1n<<BigInt(n))-1n;
 const field=Array(X+1).fill(0),prefixes=[],parents=new Set(options.prefixes??[]),waysMemo=new Map(),stat={prefixes:0,prunedByWidth:0,propagation:0,capped:0,gateLost:0,rootCount:0,accepted:0,refinedLow:0,minMasks:0,maxMasks:0,leaves:0};
 function ways(mask,level=0){const key=level+":"+mask.toString(16);if(waysMemo.has(key))return waysMemo.get(key);const t=Array(H+1).fill(0);t[0]=1;
  for(let i=level;i<high.length;i++)if(!(mask&bit(i))){const k=high[i];for(let h=H;h>=k;h--){let v=0;if(k<=W&&h>=k+1)v+=t[h-k-1];if(k+1<=W)v+=t[h-k];t[h]+=v;}}
  if(waysMemo.size>6000)waysMemo.clear();waysMemo.set(key,t);return t;}
 function classify(lowUsed,sum,chosen){const rightHeight=H-sum,total=ways(0n)[rightHeight];if(!total)return;stat.prefixes++;stat.rootCount+=total;
  const masks=[],deadline=options.searchLimit??20000;let hits=0,stopped=false,full=false;
  const memo=new Set();
  function visit(used,borrowed,from){if(full||stopped||masks.some(v=>(borrowed&v)===v))return;
   if(++hits>deadline){stopped=true;return;}let x=from;while(x<=X&&!field[x])x++;
   if(x>X){stat.leaves++;for(let j=masks.length-1;j>=0;j--)if((borrowed&masks[j])===borrowed)masks.splice(j,1);masks.push(borrowed);if(!borrowed)full=true;return;}
   const demand=field[x],key=x+":"+used.toString(16)+":"+field.slice(x).join(",");if(memo.has(key))return;memo.add(key);
   const cands=[];let suffix=[];
   for(let j=0;j<n;j++)if(!(used&bit(j))&&labels[j]<=demand){const opts=rects[j].filter(([w,h])=>h<=demand&&w<=W-x);if(opts.length)cands.push([j,opts]);}
   const keep=(1n<<BigInt(demand+1))-1n;suffix=Array(cands.length+1);suffix[cands.length]=1n;
   for(let j=cands.length-1;j>=0;j--){let a=suffix[j+1];for(const [,h]of cands[j][1])a|=suffix[j+1]<<BigInt(h);suffix[j]=a&keep;}
   if(!(suffix[0]&bit(demand)))return;
   field[x]=0;const group=[];
   function gen(j,need,remaining,extra){
    if(full||stopped)return;
    if(!need){if(extra!==borrowed&&!ways(extra)[rightHeight])return;
     for(const [w,h]of group)if(x+w<=X)field[x+w]+=h;visit(remaining,extra,x+1);
     for(const [w,h]of group)if(x+w<=X)field[x+w]-=h;return;}
    if(j===cands.length||!(suffix[j]&bit(need)))return;const [i,choices]=cands[j];
    for(const [w,h]of choices)if(h<=need){group.push([w,h]);gen(j+1,need-h,remaining|bit(i),i>=lowCount?extra|bit(i-lowCount):extra);group.pop();}
    gen(j+1,need,remaining,extra);
   }
   gen(0,demand,used,borrowed);field[x]=demand;
  }
  visit(lowUsed,0n,1);stat.propagation+=hits;
  if(stopped){stat.capped++;stat.accepted+=total;return;}
  if(full){stat.accepted+=total;return;}
  if(!masks.length){stat.gateLost+=total;return;}
  stat.minMasks+=masks.length;stat.maxMasks=Math.max(stat.maxMasks,masks.length);
  const tail=new Map();function count(i,remaining,permitted){if(remaining<0||!permitted.length)return 0;if(permitted.some(m=>(m>>BigInt(i))===0n))return ways(0n,i)[remaining];
    if(i===high.length)return 0;const key=i+":"+remaining+":"+permitted.join(",");if(tail.has(key))return tail.get(key);const k=high[i],sub=permitted.filter(m=>!(m&bit(i)));
    let ans=count(i+1,remaining,permitted);if(k<=W)ans+=count(i+1,remaining-k-1,sub);if(k+1<=W)ans+=count(i+1,remaining-k,sub);
    tail.set(key,ans);return ans;}
  const accepted=count(0,rightHeight,masks);if(accepted>total)throw Error("invalid tail union");stat.refinedLow++;stat.accepted+=accepted;
 }
 function roots(i,used,sum,chosen,code){if(sum>H)return;if(i===options.previousK&&!parents.has(code))return;if(i===lowCount){const before=stat.accepted;classify(used,sum,chosen);if(before<stat.accepted)prefixes.push(code);return;}
  roots(i+1,used,sum,chosen,code);for(const [w,h]of rects[i])if(w<=W){if(w<=X)field[w]+=h;chosen.push([i,w,h]);roots(i+1,used|bit(i),sum+h,chosen,code+(w===labels[i]?1:2)*3**i);chosen.pop();if(w<=X)field[w]-=h;}
 }if(options.previousK!==undefined){for(const original of parents){const chosen=[];let used=0n,code=original,sum=0;
  for(let i=0;i<options.previousK;i++){const slot=code%3;code=Math.floor(code/3);if(!slot)continue;const [w,h]=rects[i][slot-1];sum+=h;used|=bit(i);chosen.push([i,w,h]);if(w<=X)field[w]+=h;}
  roots(options.previousK,used,sum,chosen,original);for(const [,w,h]of chosen)if(w<=X)field[w]-=h;
 }}else roots(0,0n,0,[],0);return{W,H,lowCount,horizon:X,stat,prefixes};
}

export function highPrefixPatterns(input,n,limit=Infinity,firstStart=0,firstEnd=Infinity){
 if(n<=126)throw Error('High prefix must include label 127');
 const low=(1n<<126n)-1n,full=(1n<<BigInt(n))-1n,high=full^low,eligible=input.filter(m=>m>low&&m<=full);
 const columns=Array.from({length:n-126},(_,i)=>eligible.filter(m=>m&(1n<<BigInt(126+i))));
 const rank=columns.map((r,i)=>[i,r.length]).sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
 const bits=columns.map((_,i)=>1n<<BigInt(126+i)),patterns=new Map(),trail=[];let nodes=0,work=0,limited=false,totalCovers=0,completedRoots=0;
 function go(used){nodes++;const missing=high&~used;if(!missing){totalCovers++;const l=used&low;if(!patterns.has(l))patterns.set(l,trail.map(m=>m.toString(16)));return;}
  let chosen;for(let [i] of rank)if(missing&bits[i]){chosen=i;break;}const choices=columns[chosen];
  for(let j=trail.length?0:firstStart;j<choices.length&&(trail.length||j<firstEnd);j++){if(++work>limit){limited=true;return;}const m=choices[j];if(used&m)continue;trail.push(m);go(used|m);trail.pop();if(limited)return;if(!trail.length)completedRoots++;}
 }
 go(0n);return {n,eligible:eligible.length,rootLabel:127+rank[0][0],rootChoices:rank[0][1],firstStart,firstEnd:Number.isFinite(firstEnd)?firstEnd:null,completedRoots,nodes,work,limited,totalCovers,patterns:[...patterns].map(([h,t])=>[h.toString(16),t])};
}

function segmentedCounts(limits){
 const ends=[...new Set(limits)].sort((a,b)=>a-b),max=ends.at(-1),base=Math.floor(Math.sqrt(max)),root=new Uint8Array(base+1),pr=[];
 for(let p=3;p<=base;p+=2)if(!root[p]){pr.push(p);if(p*p<=base)for(let n=p*p;n<=base;n+=2*p)root[n]=1;}
 const width=1<<19, mark=new Uint8Array(width),res=new Map();let count=0,e=0;
 while(e<ends.length&&ends[e]<3){res.set(ends[e],Number(ends[e]>=2));e++}if(max>=2)count=1;
 for(let start=3;start<=max;start+=2*width){
  const end=Math.min(max,start+2*width-2),n=Math.floor((end-start)/2)+1;
  mark.fill(0,0,n);
  for(const p of pr){if(p*p>end)break;let first=Math.max(p*p,Math.ceil(start/p)*p);if(!(first%2))first+=p;
   for(let i=(first-start)/2;i<n;i+=p)mark[i]=1;}
  let cur=0;
  while(e<ends.length&&ends[e]<=end+1){const until=Math.min(n,Math.floor((ends[e]-start)/2)+1);while(cur<until)count+=1-mark[cur++];res.set(ends[e++],count)}
  while(cur<n)count+=1-mark[cur++];
 }
 if(e!==ends.length)throw Error("unserved threshold");
 return res;
}

if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"), {isqrt,offsetEvents,exceptionalTargets}=require("./exact-prime-square-count.js");
 const expected=JSON.parse(fs.readFileSync(require("node:path").join(__dirname,"exact-prime-square-count.json"),"utf8")),limits=[0,1,2];
 for(const row of expected){const X=BigInt(row.X),r=isqrt(X);limits.push(Number(r));
  for(const [u] of offsetEvents(2n*r)){if(u>X)continue;const hi=isqrt(X-u),a=(u+1n)/2n,l=a>3n?a:3n;if(hi>=l)limits.push(Number(l-1n),Number(hi));}}
 const p=segmentedCounts(limits),actual=expected.map(row=>exceptionalTargets(BigInt(row.X),n=>p.get(n)));
 if(JSON.stringify(actual)!==JSON.stringify(expected))throw Error("unequal exact counts");
 console.log(JSON.stringify({segmented_through:Math.max(...p.keys()),thresholds:p.size,checked:actual,exit:0},null,2));
}

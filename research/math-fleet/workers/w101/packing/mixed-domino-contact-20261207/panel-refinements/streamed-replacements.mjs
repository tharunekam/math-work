function streamedReplacements(raw,geo,rr,cap){
 const limit=1n<<BigInt(cap),max=1n<<BigInt(Math.max(...rr.map(r=>r[0]),cap)),prefix=limit-1n,by=new Map;let parents=0n;
 for(const [k,h]of rr){const m=BigInt('0x'+h),b=1n<<BigInt(k-1);if(m>=b)throw Error('invalid refinement');
  if(m>=limit)continue;let row=by.get(b);if(!row)by.set(b,row=new Map);row.set(m,h);parents|=b;}
 const seenInput=new Set(geo.map(z=>BigInt('0x'+z[0]))),baseline=new Set([...seenInput].filter(m=>m<limit));
 let m=0n,v=0n,p=0n;for(const b of raw){v|=BigInt(b&127)<<p;if(b&128){p+=7n;continue;}m+=v;v=p=0n;if(m>=limit)break;baseline.add(m);}
 const out=new Map;let source=0,possible=0,tried=0,pairs=0,minArea=Infinity;const full=[];
 function test(x){if(x>=max)return;source++;const high=x&~prefix;if(high&&(high&(high-1n)))return;
  let bits=high||x&parents;if(!(bits&parents))return;possible++;let side=0;
  while(bits){const bit=bits&-bits;bits^=bit;const rules=by.get(bit);if(!rules)continue;const rest=x^bit;
   for(const [m,h]of rules){tried++;if(rest&m)continue;pairs++;const n=rest|m;if(baseline.has(n)||out.has(n))continue;
    if(!side){let z=x,A=0;while(z){const b=z&-z;z^=b;const k=b.toString(2).length;A+=k*(k+1);}side=Math.sqrt(A);if(!Number.isInteger(side))throw Error('invalid source');}
    out.set(n,[n.toString(16),side,x.toString(16),bit.toString(2).length,h]);minArea=Math.min(side,minArea);
   }
  }
 }
 m=0n;v=0n;p=0n;for(const b of raw){v|=BigInt(b&127)<<p;if(b&128){p+=7n;continue;}m+=v;v=p=0n;if(m>=max)break;seenInput.delete(m);test(m);}
 for(const x of seenInput)test(x);
 const targets=new Map,short=[],prefixes=[];for(let n=1;n<=cap;n++){prefixes[n]=(1n<<BigInt(n))-1n;const a=n*(n+1)*(n+2)/3;for(let w=2;w*w<a;w+=2){const s=Math.sqrt(a-w*w);if(!Number.isInteger(s)||s%2)continue;if(!targets.has(w))targets.set(w,[]);targets.get(w).push([n,s]);}}
 const minima=new Map;for(const [m,r]of out)for(const [n,s]of targets.get(r[1])||[]){if(m>prefixes[n])continue;const z=prefixes[n]^m;if(!z||z.toString(2).length>=s)continue;
  let count=0,x=z;while(x){count++;x&=x-1n;}const rr=[count,n,s,z.toString(16),[r[0]]];if(baseline.has(z)||out.has(z))full.push(rr);if(count<=24)short.push(rr);if(!minima.has(n)||minima.get(n)[0]>count)minima.set(n,rr);}
 return{cap,source,possible,tried,pairs,baseline:baseline.size,novel:out.size,usedRules:[...by.values()].reduce((s,m)=>s+m.size,0),minArea,full,short,minima:[...minima.values()],rows:[...out.values()]};
}
export { streamedReplacements };

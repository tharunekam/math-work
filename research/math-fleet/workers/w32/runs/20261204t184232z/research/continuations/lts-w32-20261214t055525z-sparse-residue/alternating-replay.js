// node alternating-replay.js alternating-cover.json residue-biclique.json > alternating-replay.json
function replay(data,old){
 function norm(x,y){return ((2n*x-y)**2n+3n*y*y)/4n}
 function d(a,b){return norm(a[0]-b[0],a[1]-b[1])}
 const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a,mod=(a,p)=>(a%p+p)%p;
 const key=z=>z.join(",");
 function roots(p){let a=[];for(let t=0n;t<p;t++)if((t*t+t+1n)%p===0n)a.push(t);if(a.length!==2)throw Error("not split");return a}
 function digest(rows){let h=14695981039346656037n;for(let [l,c]of rows)for(let ch of l+":"+c+";")h=BigInt.asUintN(64,(h^BigInt(ch.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")}
 let edges=0,blockChecks=0,residueEntries=0,pointConstraints=0;
 function cover(A,B,blocks){
   let out=[];
   for(let J of blocks){
     let slots=J.flatMap(p=>roots(BigInt(p)).map(t=>({p:BigInt(p),t})));
     let R=z=>slots.map(s=>mod(z[0]+s.t*z[1],s.p));
     let a=A.map(R),b=B.map(R),m=slots.length;
     const common=(v,s)=>v.every(x=>x[s]===v[0][s]);
     let s=slots.findIndex((_,i)=>common(b,i)),doubleSide,patterns=new Map();
     if(s>=0){
       doubleSide="B";let a0=a.find(x=>x[s]!==b[0][s]);if(!a0)throw Error("common divisor in primitive seed");
       for(let v of b){let t=v.findIndex((x,i)=>i!==s&&x===a0[i]);if(t<0)throw Error("missing second slot");patterns.set(s+","+t,[s,t]);pointConstraints++}
     }else{
       doubleSide="A";let witnesses=slots.map((_,i)=>b.find(x=>x[i]!==b[0][i]));
       for(let u of a){let s=u.findIndex((x,i)=>x===b[0][i]);if(s<0)throw Error("missing first slot");let t=u.findIndex((x,i)=>i!==s&&x===witnesses[s][i]);if(t<0)throw Error("missing second slot");patterns.set(s+","+t,[s,t]);pointConstraints++}
     }
     if(patterns.size>m*(m-1))throw Error("pattern cap");
     let other=doubleSide==="A"?b:a,pin=doubleSide==="A"?a[0]:b[0];
     for(let u of other){if(!u.some((x,i)=>x===pin[i]))throw Error("single slot cover");pointConstraints++}
     out.push({block:J,doubleSide,actualPatterns:patterns.size,uniformCap:m*(m-1)});
   }
   return out;
 }
 let rows=[];
 for(let row of data.results){
   let A=row.A.map(z=>z.map(BigInt)),B=row.B.map(z=>z.map(BigInt)),P=BigInt(row.period),n=row.n,all=[...A,...B];
   if(A.length!==n||B.length!==n||new Set(all.map(key)).size!==2*n)throw Error("sizes");
   let rad2=all.map(z=>norm(...z)).reduce((a,b)=>a>b?a:b,0n);if(rad2.toString()!==row.radius2||4n*rad2>=P)throw Error("radius");
   for(let side of [0,1]){
      let rr=row.blocks.flat().map(p=>[BigInt(p),roots(BigInt(p))[side]]),S=new Set();
      for(let z of all){S.add(rr.map(([p,t])=>mod(z[0]+t*z[1],p).toString()).join(","));residueEntries++}
      if(S.size!==2*n)throw Error("residue injection");
   }
   let hist=new Map(),counts=row.blocks.map(()=>[0,0,0]),g=0n,pinsA=[],pinsB=Array.from({length:n},()=>new Map());
   for(let a of A){
     let pin=new Map();
     for(let [j,b]of B.entries()){
       let l=d(a,b),s=l.toString();edges++;g=gcd(g,l);hist.set(s,(hist.get(s)||0)+1);pin.set(s,(pin.get(s)||0)+1);pinsB[j].set(s,(pinsB[j].get(s)||0)+1);
       for(let [i,J]of row.blocks.entries()){
          let p=l%BigInt(J[0])===0n,q=l%BigInt(J[1])===0n;if(!p&&!q)throw Error("cover");counts[i][p&&q?2:p?0:1]++;blockChecks++;
       }
     }pinsA.push(pin)
   }
   let labels=[...hist.entries()].sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);
   if(hist.size!==row.K||g!==1n||JSON.stringify(counts)!==JSON.stringify(row.counts)||digest(labels)!==row.paletteHistogramFNV64)throw Error("hist mismatch");
   let cert=cover(A,B,row.blocks);
   rows.push({fi:row.fi,n,K:hist.size,digest:digest(labels),maxPinnedMultiplicity:Math.max(...[...pinsA,...pinsB].map(m=>Math.max(...m.values()))),bestPinDistinct:Math.max(...[...pinsA,...pinsB].map(m=>m.size)),minPinDistinct:Math.min(...[...pinsA,...pinsB].map(m=>m.size)),cover:cert});
 }
 let previous=old.results.filter(r=>r.primitive).map(r=>({ci:r.ci,n:r.n,cover:cover(r.primitive.A.map(z=>z.map(BigInt)),r.primitive.B.map(z=>z.map(BigInt)),r.blocks)}));
 return {rows,previous,edges,blockChecks,residueEntries,pointConstraints};
}
const fs=require('fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));

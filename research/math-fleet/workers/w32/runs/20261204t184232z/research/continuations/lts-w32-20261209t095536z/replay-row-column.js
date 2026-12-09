const fs = require('node:fs');
const replay = function(files){
 const mod=(x,p)=>(x%p+p)%p,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};const N=(x,y)=>x*x+y*y;
 let results=[],pairs=0,localChecks=0,selectedChecks=0,decodeChecks=0,vectorChecks=0,subperiodPairs=0,forcedDistinct=0;
 for(const {name,data} of files){
  const dual=name.startsWith("dual"),p=dual?data.primes.map(BigInt):data.primes.map(z=>BigInt(z[0]));
  const gen=dual?data.generators.map(z=>z.map(BigInt)):data.primes.map(z=>z.slice(1).map(BigInt));let q=p.reduce((a,b)=>a*b,1n);
  for(let z=0;z<p.length;z++)if(N(...gen[z])!==p[z])throw Error("prime generator");
  for(const test of data.cases){
   const mode=test.stat.mode,n=test.stat.n;
   let P=[test.A,test.B].map((S,color)=>S.map(pt=>{
    const [x,y]=pt.xy.map(BigInt);let full=p.map((z,l)=>x%z===0n&&y%z===0n);
    let sel=dual?pt.selected:Array.from({length:9},(_,l)=>l).filter(l=>{let r=Math.floor(l/3),c=l%3,i=pt.row,nf=color===0?r===i:c===i;return mode==="all"||mode==="partial"&&(color===0?(nf?c<2:r===(i===0?1:0)):(nf?r<2:c===(i===0?1:0)))});
    if(mod(x+y,2n)!==BigInt(color))throw Error("parity");
    for(let l=0;l<p.length;l++){
     let [a,b]=gen[l];if(color===1)b=-b;
     let expected=l<9?(dual?(color===0?Math.floor(l/3)===pt.row:l%3===pt.row):(color===0?Math.floor(l/3)!==pt.row:l%3!==pt.row)):l-9!==pt.large;
     if(full[l]!==expected||mod(b*x-a*y,p[l]))throw Error("type");
     if(sel.includes(l)){if(full[l])b=-b;const u=a*x+b*y,v=a*y-b*x;if(u%p[l]||v%p[l]||mod(b*(u/p[l]-1n)-a*(v/p[l]),p[l]))throw Error("selected residue");selectedChecks++}
    }
    return {x,y,full,sel,row:pt.row,large:pt.large}
   }));
   if(P[0].length!==n||P[1].length!==n||new Set(P.flat().map(a=>a.x+","+a.y)).size!==2*n)throw Error("cardinality");
   let all=new Set(),r0=P[0].map(()=>new Set()),r1=P[1].map(()=>new Set()),classByLabel=new Map(),classByFingerprint=new Map(),vec=new Set(),g=0n,both=0,shared=0,covered=0,largest=0n;let rowCounts=new Map();
   for(const a of P.flat()){const z=N(a.x,a.y);if(z>largest)largest=z}
   const subperiod=4n*largest<q*q;
   for(let i=0;i<n;i++)for(let j=0;j<n;j++){
    const a=P[0][i],b=P[1][j],k=N(a.x,a.y)+N(b.x,b.y)-2n*(a.x*b.x+a.y*b.y);
    if(k<=0n)throw Error("positive");
    let sa=false,sb=false,da=false,db=false,ca=false,cb=false;
    let fingerprint=0;
    for(let l=0;l<p.length;l++){
     const z=p[l],af=a.full[l],bf=b.full[l],val=k%z===0n,extra=k%(z*z)===0n;
     if(val!==(af||bf))throw Error("mismatch");
     if(af&&bf){if(!extra)throw Error("shared");if(l<9)sa=true;else sb=true}
     if(af!==bf){if(extra){if(af)da=true;else db=true}if(a.sel.includes(l)&&b.sel.includes(l)){if(!extra)throw Error("selected edge");if(af)ca=true;else cb=true}}
     if(l<9&&!val)fingerprint|=1<<l;localChecks++
    }
    if(sa&&sb)shared++;if(da&&db)both++;if(ca&&cb)covered++;
    const row=a.row+","+b.row;
    if(classByLabel.has(k)&&classByLabel.get(k)!==row)throw Error("cross-class label overlap");
    classByLabel.set(k,row);if(classByFingerprint.has(fingerprint)&&classByFingerprint.get(fingerprint)!==row)throw Error("fingerprint ambiguity");
    classByFingerprint.set(fingerprint,row);rowCounts.set(row,(rowCounts.get(row)||0)+1);decodeChecks++;
    const v=(a.x-b.x)+","+(a.y-b.y);if(subperiod&&vec.has(v))throw Error("cross vector repeat");vec.add(v);vectorChecks++;
    all.add(k);r0[i].add(k);r1[j].add(k);g=gcd(g,k);pairs++;
   }
   if(subperiod)subperiodPairs+=n*n;
   if(mode!=="none"&&all.size===n*n)forcedDistinct+=n*n;
   const minPin=Math.min(...r0.concat(r1).map(s=>s.size));
   if(all.size!==test.stat.K||both!==test.stat.both||shared!==test.stat.shared||covered!==test.stat.covered||String(g)!==test.stat.gcd||minPin!==test.stat.minPin)throw Error("stats");
   if(classByFingerprint.size!==9||rowCounts.size!==9)throw Error("class count");
   results.push({file:name,mode,n,K:all.size,gcd:String(g),both,shared,covered,minPin,fingerprintClasses:classByFingerprint.size,actualVectorCount:vec.size,subperiod,physicalRadiusLT2pct:2500n*largest<q*q,actualSquareRadius:String(largest)});
  }
 }
 // Exhaust all row/column pairs, including t=2, by a second characteristic-set formulation.
 let combinatorialPairs=0;
 for(let t=2;t<=40;t++)for(const dual of [false,true]){
  const map=new Map();
  for(let i=0;i<t;i++)for(let j=0;j<t;j++){
   let code=[];for(let r=0;r<t;r++)for(let c=0;c<t;c++)if(dual?r!==i&&c!==j:r===i&&c===j)code.push(r*t+c);
   const key=code.join(",");if(map.has(key))throw Error("duplicate code");map.set(key,[i,j]);combinatorialPairs++;
  }
 }
 return {results,pairs,localChecks,selectedChecks,decodeChecks,vectorChecks,subperiodPairs,forcedDistinct,combinatorialPairs}
};
console.log(JSON.stringify(replay(['row-column.json','dual-row-column.json'].map(name=>({name,data:JSON.parse(fs.readFileSync(name,'utf8'))}))),null,2));

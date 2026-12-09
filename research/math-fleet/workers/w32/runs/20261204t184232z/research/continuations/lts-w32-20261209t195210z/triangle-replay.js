// node triangle-replay.js triangle-star.json triangle-overlay.json ../lts-w32-20261209t184940z/nonparallel-reflections.json
function replay(input,overlay,prev){
 const ps=input.ps.map(BigInt),gs=input.gs.map(z=>z.map(BigInt)),g=input.g.map(BigInt),S=g[0]**2n+g[1]**2n,R=BigInt(input.R),Q=BigInt(input.Q),ord=(a,b)=>a<b?-1:a>b?1:0,abs=a=>a<0n?-a:a,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;},norm=z=>z[0]**2n+z[1]**2n,distance=(a,b)=>(a[0]-b[0])**2n+(a[1]-b[1])**2n,det=(a,b)=>a[0]*b[1]-a[1]*b[0],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],key=z=>z.join(","),assert=(x,msg)=>{if(!x)throw Error(msg);};
 const orb=p=>{let [x,y]=p.map(BigInt);return [[x,y],[-y,x],[-x,-y],[y,-x]];},len=a=>{a.sort(ord);let k=0;for(let i=0;i<a.length;i++)if(i===0||a[i]!==a[i-1])k++;return k;};
 let mixed=0,blockChecks=0,signatureChecks=0,witnessChecks=0,separationChecks=0,checks=[];
 const configs=[{name:"control",A:input.baseline,stats:input.baselineStats},{name:"nonparallel control",A:prev.best.A,stats:prev.best.stats},...input.results.map(r=>({...r,name:"full "+r.c})),...overlay.out.map(r=>({...r.best,name:r.best.name+" overlay "+r.best.c}))];
 for(let r of configs){let pts=r.A.map(c=>c.flatMap((t,i)=>t.flatMap(a=>orb(a.z).map(z=>({z,t:i,E:a.E}))))),n=pts[0].length;assert(n===256&&pts[1].length===n&&new Set(pts.flat().map(a=>key(a.z))).size===2*n,"size");let rad=0n;
 for(let c=0;c<2;c++)for(let a of pts[c]){let [x,y]=a.z;assert(norm(a.z)>0n&&norm(a.z)<=R&&((x+y)%2n+2n)%2n===BigInt(c),"radius parity");if(norm(a.z)>rad)rad=norm(a.z);
 for(let i=0;i<8;i++){let [u,v]=gs[i],p=ps[i],actual=(x*u+y*v)%p===0n&&(y*u-x*v)%p===0n,conj=(x*u-y*v)%p===0n&&(y*u+x*v)%p===0n,bit=i<4?a.t>>1:a.t&1,expected=c===0?((i%4)>>1)===bit:(i&1)===bit;assert(actual===expected&&conj===a.E.includes(i),"prime status");signatureChecks++;}}
 let all=[],selected=[],rows=[[],[]],cols=Array.from({length:n},()=>[]),gg=0n;
 for(let a of pts[0]){let row=[];for(let j=0;j<n;j++){let b=pts[1][j],k=distance(a.z,b.z);assert(k>0n,"zero");assert(k%ps[2*(a.t>>1)+(b.t>>1)]===0n&&k%ps[4+2*(a.t&1)+(b.t&1)]===0n,"coverage");blockChecks+=2;mixed++;all.push(k);if(a.t===0&&b.t===0)selected.push(k);gg=gcd(gg,k);row.push(k);cols[j].push(k);}rows[0].push(row);}rows[1]=cols;
 let maxFiber=0,minPin=n,tripleCounts=[0,0];for(let c=0;c<2;c++)for(let row of rows[c]){row.sort(ord);let f=1,distinct=1;for(let i=1;i<=n;i++){if(i<n&&row[i]===row[i-1]){f++;continue;}if(f>=3)tripleCounts[c]++;maxFiber=Math.max(maxFiber,f);if(i<n)distinct++;f=1;}minPin=Math.min(minPin,distinct);}
 let K=len(all),pairK=len(selected);assert(K===r.stats.K&&pairK===r.stats.pairK&&gg===1n&&4n*rad<Q,"palettes");if(r.stats.maxFiber!==undefined)assert(maxFiber===r.stats.maxFiber,"fiber");
 if(r.witness){let c=r.c,pins=r.pins.map(z=>z.map(BigInt)),pSet=new Set(pts[c].map(a=>key(a.z))),tSet=new Set(pts[1-c].map(a=>key(a.z)));for(let cluster of r.witness){let z=cluster.map(p=>p.map(BigInt));assert(new Set(z.map(key)).size===4&&z.every(p=>tSet.has(key(p)))&&pins.every(p=>pSet.has(key(p))),"witness membership");for(let i=0;i<3;i++){let sides=i===0?[1,2]:i===1?[1,3]:[2,3];for(let j of sides){assert(distance(pins[i],z[0])===distance(pins[i],z[j]),"witness distance");witnessChecks++;}}}
 let L=BigInt(c?input.P:input.L),P=BigInt(c?input.L:input.P);function quotient(z,m){let [x,y]=z,[u,v]=g,d=m*S,a=x*u+y*v,b=y*u-x*v;assert(a%d===0n&&b%d===0n,"quotient");return [a/d,b/d];}
 let us=pins.map(z=>quotient(z,P)),ds=[sub(us[1],us[0]),sub(us[2],us[0]),sub(us[2],us[1])].map(z=>{let d=gcd(...z);return z.map(x=>x/d);}),qs=ds.map(z=>norm(z)/gcd(norm(z),2n)),qprod=qs.reduce((a,b)=>a*b,1n);assert(8n*qprod>=L**3n,"area product");for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)assert(det(ds[i],ds[j])%L===0n&&gcd(qs[i],qs[j])===1n,"directions");
 let anchors=r.witness.map(z=>quotient(z[0].map(BigInt),L));for(let i=0;i<anchors.length;i++)for(let j=i+1;j<anchors.length;j++){assert(distance(anchors[i],anchors[j])%qprod===0n,"anchor separation");separationChecks++;}
 }
 checks.push({name:r.name,K,pairK,rad:String(rad),minPin,maxFiber,tripleCounts});
 }
 // Independently stress the norm divisibility implication for primitive directions.
 let synthetic=0;for(let a=-20;a<=20;a++)for(let b=-20;b<=20;b++){let d=[BigInt(a),BigInt(b)];if(gcd(...d)!==1n)continue;let q=norm(d)/gcd(norm(d),2n);for(let s=-7;s<=7;s++)for(let t=-7;t<=7;t++){let h=[BigInt(s)*d[0]+q*BigInt(t),BigInt(s)*d[1]-q*BigInt(t+1)];assert(det(d,h)%q===0n&&norm(h)%q===0n,"synthetic norm");synthetic++;}}
 return {mixed,blockChecks,signatureChecks,witnessChecks,separationChecks,synthetic,checks};
}
console.log(JSON.stringify(replay(...process.argv.slice(2).map(p=>JSON.parse(require('fs').readFileSync(p,'utf8')))),null,2));

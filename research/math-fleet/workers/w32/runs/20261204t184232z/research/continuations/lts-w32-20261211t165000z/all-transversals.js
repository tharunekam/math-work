function evaluate(input){
 const {name,groups}=input;const g=groups.length,assert=(b,m)=>{if(!b)throw Error(m||"assert")};
 const used=new Set(groups.flat(2)),prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
 function next(start){let p=start+(1-start%4+4)%4;while(used.has(p)||!prime(p))p+=4;used.add(p);return p;}
 const rows=[],idx=[];for(let h=0;h<g;h++){const u=h%3===0?1:h%3===1?1:2,v=h%3===0?2:3,j=6-u-v;const inds=[];for(const pair of groups[h]){assert(pair.length===2&&pair.every(p=>p%4===1&&prime(p)),"designated prime");inds.push(rows.length);rows.push({p:pair[0],q:pair[1],u,v,j,active:next(1009)})}idx.push(inds)}
 assert(new Set(groups.flat(2)).size===groups.flat(2).length,"duplicate");const tail=[next(1009),next(1009),next(1009)];
 const mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]],norm=z=>z[0]*z[0]+z[1]*z[1],prod=a=>a.reduce((x,y)=>x*y,1n);
 const gauss=new Map();function fac(p){if(gauss.has(p))return gauss.get(p);for(let a=1;a*a<=p;a+=2){const b=Math.floor(Math.sqrt(p-a*a));if(b%2===0&&a*a+b*b===p){const z=[BigInt(a),BigInt(b)];gauss.set(p,z);return z}}throw Error("factor "+p)}
 const Q=prod(rows.flatMap(r=>[r.p,r.q,r.active]).concat(tail).map(BigInt));const Rn=rows.length;
 const bit=(t,i)=>(t>>i)&1,pop=t=>{let s=0;while(t){s+=t&1;t>>>=1}return s;};
 const par=(t,I)=>I.reduce((s,i)=>s^bit(t,i),0);
 const Atypes=[],Btypes=[];for(let t=0;t<2**Rn;t++){if(idx.every(I=>par(t,I)===0))Atypes.push(t);if(idx.every(I=>par(t,I)===1))Btypes.push(t)}
 function point(t,a){let z=[1n,0n];for(let i=0;i<Rn;i++){const r=rows[i],chosen=bit(t,i)?r.q:r.p;for(let [p,j] of [[r.p,r.u],[r.q,r.v],[r.active,r.j]]){let w=fac(p);if(p===chosen)w=[BigInt(p),0n];else if(pop(a&j)%2)w=[w[0],-w[1]];z=mul(z,w)}}for(let j=1;j<=3;j++){let w=fac(tail[j-1]);if(pop(a&j)%2)w=[w[0],-w[1]];z=mul(z,w)}return z;}
 const A=Atypes.flatMap(t=>[0,1,2,3].map(a=>point(t,a))),B=Btypes.flatMap(t=>[0,1,2,3].map(a=>point(t,a))),M=Atypes.length,n=A.length;assert(n===B.length&&n===4*M&&M===2**(Rn-g));
 const key=z=>z.join(","),AC=A.map(z=>[(z[0]-1n)/2n,z[1]/2n]),BC=B.map(z=>[(-z[0]-1n)/2n,-z[1]/2n]);assert(new Set(AC.concat(BC).map(key)).size===2*n,"disjoint");assert(A.concat(B).every(z=>z[0]%2n!==0n&&z[1]%2n===0n),"parity");
 const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t}return a},dist=(a,b)=>{const d=(a[0]+b[0])**2n+(a[1]+b[1])**2n;assert(d>0n&&d%4n===0n);return d/4n;};
 const palette=new Set();let G=0n,minA=n,minB=n;const bp=Array.from({length:n},()=>new Set());for(const a of A){const pin=new Set();for(let j=0;j<n;j++){const d=dist(a,B[j]);pin.add(d);bp[j].add(d);palette.add(d);if(G!==1n)G=gcd(G,d)}minA=Math.min(minA,pin.size)}for(const s of bp)minB=Math.min(minB,s.size);
 const radius=A.concat(B).reduce((x,y)=>norm(y)>x?norm(y):x,0n);assert(radius<Q**4n,"subperiod");
 const amap=new Map(Atypes.map((t,i)=>[t,A[4*i]])),bmap=new Map(Btypes.map((t,i)=>[t,B[4*i]]));
 const trans=[];function tr(h,J){if(h===g)trans.push(J);else for(const i of idx[h])tr(h+1,J.concat(i))}tr(0,[]);
 const selected=new Map(),capacity=new Map(),scoreHist=new Map();let chargedChecks=0,roundChecks=0,profileClasses=0,transMin=M,transMax=0,injective=0,selectedEdges=0,dirtyMax=0,cleanEdges=0;
 const val=(r,p)=>{let a=0;while(r%p===0n){r/=p;a++}return [a,r]};
 const inc=(map,k,v=1)=>map.set(k,(map.get(k)||0)+v);
 function groupcap(V){let cap=1,z=0,d=0;for(const I of idx){let zz=0,dd=0;for(const i of I){const r=rows[i],a=V%BigInt(r.p)===0n,b=V%BigInt(r.q)===0n;zz+=(!a&&!b)?1:0;dd+=(a&&b)?1:0}assert(zz<=1);z+=zz;d+=dd;cap*=zz?2**dd:(I.length-dd)*2**dd+(dd?dd*2**(dd-1):0);}return {cap,z,d}}
 for(const J of trans){
   const jset=new Set(J),common=idx.map(I=>I.filter(i=>!jset.has(i))),flip=J.reduce((s,i)=>s+(1<<i),0),R=[],classes=new Map();
   for(let s=0;s<2**g;s++){
     let x=[1n,0n],y=[1n,0n];for(let h=0;h<g;h++){const row=rows[J[h]],a=fac(row.p),b=fac(row.q);x=mul(x,bit(s,h)?b:a);y=mul(y,bit(s,h)?a:b)}
     const d=dist(x,y);R.push(d);assert(d<=prod(J.map(i=>BigInt(Math.max(rows[i].p,rows[i].q)))),"residual max");
     let rem=d;const ex=[],tot=[],sig=[];for(let h=0;h<g;h++){let sum=0;for(const i of common[h]){let a,b;[a,rem]=val(rem,BigInt(rows[i].p));[b,rem]=val(rem,BigInt(rows[i].q));ex.push(a);tot.push(a+b);sum+=a}sig.push((sum+common[h].length-bit(s,h))%2)}
     const k=rem+"|"+tot.join(",")+"|"+sig.join(",");if(!classes.has(k))classes.set(k,{sig,ex:[]});classes.get(k).ex.push(ex)
   }
   const anchor=new Set();for(const t of Atypes){
     const s=J.reduce((s,i,h)=>s+(bit(t,i)<<h),0);let F=1n;for(const I of common)for(const i of I)F*=BigInt(bit(t,i)?rows[i].q:rows[i].p);
     const d=dist(amap.get(t),bmap.get(t^flip));assert(d===Q*F*R[s]&&palette.has(d),"actual factorization");anchor.add(d);inc(selected,d);selectedEdges++;
     const V=d/Q;let f=capacity.get(d);if(!f){f=groupcap(V);capacity.set(d,f)}let charged=1n,cnt=0;
     for(let i=0;i<Rn;i++){const p=BigInt(rows[i].p),q=BigInt(rows[i].q),ap=V%p===0n,aq=V%q===0n;if(jset.has(i)){if(ap){charged*=p;cnt++}if(aq){charged*=q;cnt++}}else if(ap&&aq){charged*=bit(t,i)?p:q;cnt++}}
     assert(R[s]%charged===0n&&cnt===f.d+g-f.z,"weighted prime budget");chargedChecks++;dirtyMax=Math.max(dirtyMax,cnt);if(f.cap===1)cleanEdges++;
   }
   let predicted=0;for(const cls of classes.values()){
      const parityWords=[];function words(h,es){if(h===g){parityWords.push(es);return}const k=common[h].length;for(let w=0;w<2**k;w++)if(pop(w)%2===cls.sig[h])words(h+1,es.concat(Array.from({length:k},(_,i)=>bit(w,i))))}words(0,[]);
      for(const es of parityWords){const projections=new Set(cls.ex.map(ex=>ex.map((a,i)=>Math.floor((a+1-es[i])/2)).join(",")));predicted+=projections.size;roundChecks++}
   }
   assert(predicted===anchor.size,"rounding exact union");profileClasses+=classes.size;transMin=Math.min(transMin,anchor.size);transMax=Math.max(transMax,anchor.size);injective+=anchor.size===M?1:0;
 }
 let maxFiber=0;for(const [d,m] of selected){const f=capacity.get(d);assert(m<=f.cap,"actual fiber capacity");inc(scoreHist,f.cap,m);maxFiber=Math.max(maxFiber,m)}
 let num=0n,den=1n;for(const [c,m] of scoreHist){num=num*BigInt(c)+BigInt(m)*den;den*=BigInt(c);const q=gcd(num,den);num/=q;den/=q}
 assert(num<=BigInt(selected.size)*den&&selectedEdges===M*trans.length);
 const flat=groups.flat(2),P=BigInt(Math.min(...flat)),U=BigInt(Math.max(...flat)),comparable=U**BigInt(g)<P**BigInt(g+1);
 if(comparable)assert(selected.size>=M,"comparable theorem");
 return {name,groups,rows,tail,n,M,K:palette.size,gcd:G.toString(),minA,minB,radius2:radius.toString(),Q:Q.toString(),subperiod:true,comparable,completeEdges:n*n,selectedEdges,selectedPalette:selected.size,selectedMaxFiber:maxFiber,capacityLowerNumerator:num.toString(),capacityLowerDenominator:den.toString(),capacityLowerCeil:Number((num+den-1n)/den),capacityHistogram:[...scoreHist].sort((a,b)=>a[0]-b[0]),zeroAmbiguityEdges:cleanEdges,weightedChecks:chargedChecks,maxChargedPrimes:dirtyMax,transversals:trans.length,injectiveTransversals:injective,transversalMin:transMin,transversalMax:transMax,roundingChecks:roundChecks,profileClasses};
}
const fs=require('fs'); const cases=JSON.parse(fs.readFileSync(process.argv[2]||'cases.json','utf8')); console.log(JSON.stringify(cases.map(evaluate),null,2));

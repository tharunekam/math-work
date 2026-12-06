function experiment(){
 const mod=(x,p)=>((x%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a;
 const inv=(a,p)=>{for(let x=1;x<p;x++)if(mod(a*x,p)===1)return x;throw Error("inverse")};
 const root=p=>{for(let r=1;r<p;r++)if(r*r%p===p-1)return r;throw Error("not split")};
 const cases=[];
 for(const blocks of [[[5,13,17],[29,37,41]],[[5,13,29],[53,61,73]],[[13,17,29],[101,109,113]]])
 for(let share=0;share<3;share++)for(let trial=0;trial<3;trial++){
 const slots=blocks.map((block,k)=>block.map((p,j)=>({p,r:root(p),offset:mod((trial+1)*13+(j+1)*7+k*11,p)})));
 function tags(block,kind){
 const S=block[share],rest=block.filter((_,i)=>i!==share);
 const mk=(s,v)=>({...s,v:mod(s.offset+v,s.p)});
 if(kind==="E")return [0,1].map(v=>[mk(S,0),...rest.map(s=>mk(s,v))]);
 if(kind==="core")return [[mk(S,0)]];
 return [[mk(rest[0],0),mk(rest[1],1)],[mk(rest[0],1),mk(rest[1],0)]];
 }
 function cosets(k1,k2){return tags(slots[0],k1).flatMap(u=>tags(slots[1],k2).map(v=>{
 const t=u.concat(v);let M=t.reduce((z,s)=>z*s.p,1),c=0,d=0;
 for(const s of t){const m=M/s.p,e=m*inv(m%s.p,s.p);c=mod(c+e*s.v,M);d=mod(d-e*s.r,M)}
 return {M,c,d};
 }))}
 function core(pt,k){let s=slots[k][share];return mod(pt[1]+s.r*pt[0]-s.offset,s.p)===0}
 function nearest(cs,n,accept){
 for(let R=64;R<=1048576;R*=2){let out=new Map();
 for(const {M,c,d} of cs)for(let x=-R;x<=R;x++){let Y=Math.floor(Math.sqrt(R*R-x*x));let raw=c+d*x+Y;if(!Number.isSafeInteger(raw))throw Error("CRT precision");let y=mod(raw,M)-Y;for(;y<=Y;y+=M)if(accept([x,y]))out.set(x+","+y,[x,y]);}
 if(out.size>=n)return [...out.values()].sort((u,v)=>u[0]**2+u[1]**2-v[0]**2-v[1]**2||u[0]-v[0]||u[1]-v[1]).slice(0,n);
 }throw Error("radius budget "+JSON.stringify({blocks,share,trial,cs,n}));
 }
 const ac=nearest(cosets("E","core"),256,()=>true),bc=nearest(cosets("core","E"),256,()=>true),
 ao=nearest(cosets("E","off"),64,p=>!core(p,1)),bo=nearest(cosets("off","E"),64,p=>!core(p,0));
 for(const n of [16,32,64,128])for(const off of [1,n/4,n/2]){
 const used=new Set(),A=ao.slice(0,off),B=bo.slice(0,off);
 for(const p of A.concat(B)){if(used.has(String(p)))throw Error("overlap");used.add(String(p))}
 let ai=0,bi=0;while(A.length<n){while(used.has(String(ac[ai])))ai++;let p=ac[ai++];A.push(p);used.add(String(p));
 while(used.has(String(bc[bi])))bi++;p=bc[bi++];B.push(p);used.add(String(p))}
 let h=new Map(),g=0,group=[0,0,0,0],pal=[new Set(),new Set(),new Set(),new Set()];
 for(const a of A)for(const b of B){let d=(a[0]-b[0])**2+(a[1]-b[1])**2;if(!d||!Number.isSafeInteger(d))throw Error("distance");h.set(d,(h.get(d)||0)+1);g=gcd(g,d);let k=2*Number(!core(a,1))+Number(!core(b,0));group[k]++;pal[k].add(d);if(!blocks.every(bl=>bl.some(p=>d%p===0)))throw Error("coverage")}
 let hh=new Map(),gg=0n,covered=0,counts=[0,0,0,0],gpal=[new Set(),new Set(),new Set(),new Set()];
 function word(p,k){return slots[k].map(s=>mod(p[1]+s.r*p[0]-s.offset,s.p))}
 function E(w){let t=w.filter((_,i)=>i!==share);return w[share]===0&&t[0]===t[1]&&(t[0]===0||t[0]===1)}
 function L(w){let t=w.filter((_,i)=>i!==share);return w[share]===0||(t[0]===0&&t[1]===1)||(t[0]===1&&t[1]===0)}
 for(const a of A)for(const b of B){const wa=[word(a,0),word(a,1)],wb=[word(b,0),word(b,1)];if(!E(wa[0])||!L(wa[1])||!L(wb[0])||!E(wb[1]))throw Error("membership");let x=BigInt(a[0]),y=BigInt(a[1]),u=BigInt(b[0]),v=BigInt(b[1]);let d=x*x+y*y+u*u+v*v-2n*(x*u+y*v);hh.set(Number(d),(hh.get(Number(d))||0)+1);gg=gcd(gg,d);if(wa.every((w,k)=>w.some((z,j)=>z===wb[k][j])))covered++;let i=2*Number(wa[1][share]!==0)+Number(wb[0][share]!==0);counts[i]++;gpal[i].add(Number(d));}
 if(h.size!==hh.size||[...h].some(([d,m])=>hh.get(d)!==m)||BigInt(g)!==gg||covered!==n*n||String(counts)!==String(group)||String(pal.map(s=>s.size))!==String(gpal.map(s=>s.size))||String(group)!==String([(n-off)**2,(n-off)*off,off*(n-off),off**2]))throw Error("recount");
 cases.push({blocks,share,trial,n,off,A,B,palette:h.size,gcd:g,group,groupPalettes:pal.map(s=>s.size),maxNorm:Math.max(...h.keys())});
 }
 }
 return cases;
}
function auditDual(){
 const cases=[];
 for(let m=2;m<=5;m++)for(let d=1;d<=m;d++)for(const alphabet of [2,3,4]){
 let sizes=Array.from({length:m},(_,i)=>i%2===0?alphabet:alphabet+1);
 let W=[[]];for(const a of sizes)W=W.flatMap(w=>Array.from({length:a},(_,i)=>w.concat(i)));
 let e=Array(m).fill(0),f=e.map((_,i)=>Number(i<d));
 const agree=(x,y)=>x.some((v,i)=>v===y[i]);
 let L=W.filter(w=>agree(w,e)&&agree(w,f));
 let alt=W.filter(w=>w.some((v,i)=>i>=d&&v===0)||(w.some((v,i)=>i<d&&v===0)&&w.some((v,i)=>i<d&&v===1)));
 const prod=a=>a.reduce((x,y)=>x*y,1), count=prod(sizes)-2*prod(sizes.map(a=>a-1))+prod(sizes.map((a,i)=>a-(i<d?2:1)));
 let closure=W.filter(w=>L.every(z=>agree(w,z)));
 let expected=d>=2?2:sizes[0];
 if(JSON.stringify(L)!==JSON.stringify(alt)||L.length!==count||closure.length!==expected||!closure.every(w=>d>=2?(String(w)===String(e)||String(w)===String(f)):w.slice(1).every(v=>v===0)))throw Error("dual");
 cases.push({sizes,d,words:W.length,neighbors:L.length,closure:closure.length});
 }
 return cases;
}
console.log(JSON.stringify({cases:experiment(),dual:auditDual()}));

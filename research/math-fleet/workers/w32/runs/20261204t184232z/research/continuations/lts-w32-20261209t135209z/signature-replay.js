function signatures(data){
const N=z=>z[0]*z[0]+z[1]*z[1],D=(a,b)=>a[0]*b[0]+a[1]*b[1],O=([x,y])=>[[x,y],[-y,x],[-x,-y],[y,-x]],dist=(a,b)=>N(a)+N(b)-2n*D(a,b);
const selected=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
function floorSqrt(x){let lo=0n,hi=x+1n;while(hi-lo>1n){let m=(hi+lo)/2n;if(m*m<=x)lo=m;else hi=m}return lo}
function ceilSqrt(x){let y=floorSqrt(x);return y*y===x?y:y+1n}
function mul([x,y],[u,v]){return [x*u-y*v,x*v+y*u]}
const ans={configurations:0,signatureGroups:0,crossSignaturePairChecks:0,nonemptyStrictPairChecks:0,allErasedPairChecks:0,eligibleCosetChecks:0,sharedIdealBounds:0,distinctSignaturePairs:0,doubleEvents:0,allErasedOrbits:0,maxErasedClass:0,maxNonemptyStrictClass:0};
for(const d of data){
const ps=d.ps.map(BigInt),gs=d.gs.map(z=>z.map(BigInt));
for(const c of d.cases)for(const [mask,expected] of [[c.initial,c.baseline],[c.A,c.final]]){
const A=mask.map(c=>c.map(t=>t.map(z=>z.map(BigInt)))),rad=BigInt(expected.rad);
for(let color=0;color<2;color++)for(let s=0;s<4;s++)for(const a of A[color][s])for(let t=0;t<4;t++){
const T=ps.map((p,i)=>i).filter(i=>!selected(color,s,i)&&selected(1-color,t,i)),H=ps.map((p,i)=>i).filter(i=>selected(color,s,i)&&selected(1-color,t,i)),L=T.reduce((v,i)=>v*ps[i],1n),S=H.reduce((v,i)=>v*ps[i],1n),g=H.reduce((v,i)=>mul(v,gs[i]),[1n,0n]),B=A[1-color][t];
const quotient=b=>{const q=mul(b,[g[0],-g[1]]);if(q.some(v=>v%S))throw Error("shared ideal");return q.map(v=>v/S)};
const zmap=B.map(b=>{const sig=T.map(i=>b.every(v=>v%ps[i]===0n)?0:1).join("");return {b,sig,labels:new Set(O(b).map(z=>dist(a,z)))}});
const groups=new Map();for(const z of zmap){if(!groups.has(z.sig))groups.set(z.sig,[]);groups.get(z.sig).push(z)}
const cap=(1n+2n*ceilSqrt((rad+S-1n)/S)/L)**2n;
const aN=N(a),Ja=O(a)[1];
for(let i=0;i<zmap.length;i++)for(let j=0;j<i;j++)if(zmap[i].sig!==zmap[j].sig){ans.crossSignaturePairChecks++;if([...zmap[i].labels].some(v=>zmap[j].labels.has(v)))throw Error("cross signature");ans.distinctSignaturePairs++}
for(const [sig,group] of groups){
ans.signatureGroups++;const strict=T.filter((_,i)=>sig[i]==="1"),M=strict.reduce((v,i)=>v*ps[i],1n);
if(!strict.length){ans.allErasedOrbits+=group.length;ans.maxErasedClass=Math.max(ans.maxErasedClass,group.length);if(4n*BigInt(group.length)>cap)throw Error("all-erased bound");ans.allErasedPairChecks+=group.length*(group.length-1)/2;ans.sharedIdealBounds++;continue}
ans.maxNonemptyStrictClass=Math.max(ans.maxNonemptyStrictClass,group.length);
const eligible=group.map(z=>{const u=D(a,z.b),v=D(Ja,z.b),sides=[u+v-aN,u-v-aN,u+v+aN,u-v+aN];return sides.findIndex(x=>x%M===0n)});
const cosets=new Map();
for(let i=0;i<group.length;i++){if(eligible[i]<0)continue;const q=quotient(group[i].b),r=q.map(v=>((v%L)+L)%L).join(",");const s=eligible[i];if(cosets.has(s)&&cosets.get(s)!==r)throw Error("CRT coset");cosets.set(s,r);ans.eligibleCosetChecks++}
const deg=group.map(()=>0);
for(let i=0;i<group.length;i++)for(let j=0;j<i;j++){ans.nonemptyStrictPairChecks++;const k=[...group[i].labels].filter(v=>group[j].labels.has(v)).length;if(k>=2){if(k!==2||eligible[i]<0||eligible[j]<0)throw Error("edge");deg[i]++;deg[j]++;ans.doubleEvents++}}
if(deg.some(x=>x>1)||BigInt(eligible.filter(x=>x>=0).length)>cap)throw Error("matching/cap");ans.sharedIdealBounds++;
}
}
ans.configurations++;
}
}
return ans;
}
const fs=require('node:fs');console.log(JSON.stringify(signatures(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));

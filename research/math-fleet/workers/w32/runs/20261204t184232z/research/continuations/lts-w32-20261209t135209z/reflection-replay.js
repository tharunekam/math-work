function review(data){
const N=z=>z[0]*z[0]+z[1]*z[1],D=(a,b)=>a[0]*b[0]+a[1]*b[1],R=z=>[-z[1],z[0]],O=z=>[z,R(z),[-z[0],-z[1]],[z[1],-z[0]]],K=z=>z.toString(),abs=x=>x<0n?-x:x;
const gcd=(x,y)=>{x=abs(x);y=abs(y);while(y){const z=x%y;x=y;y=z}return x},dist=(a,b)=>N(a)+N(b)-2n*D(a,b);
let results={configs:0,edges:0,strictPairTests:0,actualDoubleEvents:0,sideChecks:0,matchingChecks:0,chosenPairs:0,strictResidueCapacityChecks:0,maxDoubleAtPin:0,sameRadiusImprovements:0};
for(const block of data){
const ps=block.ps.map(BigInt),gs=block.gs.map(z=>z.map(BigInt)),Q=BigInt(block.Q);
const selected=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const hasComp=(z,i)=>(z[0]*gs[i][0]-z[1]*gs[i][1])%ps[i]===0n&&(z[0]*gs[i][1]+z[1]*gs[i][0])%ps[i]===0n;
const hasSel=(z,i)=>(z[0]*gs[i][0]+z[1]*gs[i][1])%ps[i]===0n&&(z[1]*gs[i][0]-z[0]*gs[i][1])%ps[i]===0n;
for(const c of block.cases){
for(const [mask,expected] of [[c.initial,c.baseline],[c.A,c.final]]){
const A=mask.map(c=>c.map(t=>t.map(z=>z.map(BigInt)))),P=A.map(c=>c.flat().flatMap(O)),n=P[0].length;
const count=new Map(),pin=P.map(c=>c.map(()=>new Set()));let g=0n,rad=0n;
if(new Set(P.flat().map(K)).size!==2*n||P[1].length!==n)throw Error("disjoint");
for(let x=0;x<2;x++)for(let t=0;t<4;t++)for(const z of A[x][t]){if(abs(z[0]+z[1])%2n!==BigInt(x)||ps.some((p,i)=>hasSel(z,i)!==selected(x,t,i)||(!selected(x,t,i)&&hasComp(z,i))))throw Error("type");if(N(z)>rad)rad=N(z)}
for(let i=0;i<n;i++)for(let j=0;j<n;j++){const k=dist(P[0][i],P[1][j]);if(k<=0n)throw Error("positive");const t=Math.floor(i/(n/4)),s=Math.floor(j/(n/4));if(k%ps[2*(t>>1)+(s>>1)]||k%ps[4+2*(t&1)+(s&1)])throw Error("coverage");count.set(k,(count.get(k)||0)+1);pin[0][i].add(k);pin[1][j].add(k);g=gcd(g,k);results.edges++}
const pinSizes=pin.flat().map(x=>x.size);if(count.size!==expected.K||g!==BigInt(expected.gcd)||rad!==BigInt(expected.rad)||4n*rad>=Q||Math.min(...pinSizes)!==expected.minPin||2*n*n-pinSizes.reduce((a,b)=>a+b,0)!==expected.pinDeficit)throw Error("metrics");
for(let x=0;x<2;x++)for(let s=0;s<4;s++)for(const a of A[x][s]){
let atPin=0;
for(let t=0;t<4;t++){
const T=ps.map((p,i)=>i).filter(i=>!selected(x,s,i)&&selected(1-x,t,i)),B=A[1-x][t],strict=B.filter(b=>T.every(i=>!hasComp(b,i))),L=T.reduce((l,i)=>l*ps[i],1n),aN=N(a),jA=R(a),deg=strict.map(()=>0),eligible=new Set();
for(let i=0;i<strict.length;i++){
const b=strict[i],u=D(a,b),v=D(jA,b),sides=[u+v-aN,u-v-aN,u+v+aN,u-v+aN];const good=sides.map((z,k)=>z%L===0n?k:-1).filter(k=>k>=0);
if(good.length>1)throw Error("multiple side residues");if(good.length)eligible.add(i);
for(let j=0;j<i;j++){const w=strict[j],l=O(b).map(z=>dist(a,z)),m=O(w).map(z=>dist(a,z));results.strictPairTests++;if(new Set(l).size!==4||new Set(m).size!==4)throw Error("within orbit");const common=l.filter(k=>m.includes(k));if(common.length>=2){if(common.length!==2)throw Error("triple");deg[i]++;deg[j]++;atPin++;results.actualDoubleEvents++;
const ij=l.map((k,h)=>[h,m.indexOf(k)]).filter(z=>z[1]>=0);const phase=(ij[0][1]-ij[0][0]+4)%4;if(ij.some(([r,q])=>(q-r+4)%4!==phase))throw Error("phase");
const aligned=O(w)[phase];if((b[0]-aligned[0])%L||(b[1]-aligned[1])%L)throw Error("residue alignment");
const ui=D(a,b),vi=D(jA,b),ss=[ui+vi-aN,ui-vi-aN,ui+vi+aN,ui-vi+aN];if(ss.filter(z=>z%L===0n).length!==1)throw Error("side");
for(const p of T.map(i=>ps[i])){if(ss.filter(z=>z%p===0n).length!==1)throw Error("individual side");results.sideChecks++}
}}
}
if(deg.some(d=>d>1))throw Error("degree");
results.matchingChecks+=strict.length;
if(deg.reduce((u,v)=>u+v,0)>eligible.size)throw Error("eligible capacity");
// Exact integer bound using ceil sqrt(rad), valid enclosing coordinate box.
let lo=0n,hi=rad+1n;while(hi-lo>1n){const mid=(lo+hi)/2n;if(mid*mid>=rad)hi=mid;else lo=mid}
const cap=(1n+2n*hi/L)**2n;if(BigInt(eligible.size)>cap)throw Error("CRT disk bound");results.strictResidueCapacityChecks++;
}
results.maxDoubleAtPin=Math.max(results.maxDoubleAtPin,atPin);
}
results.configs++;
}
for(const hit of c.chosen)for(const pair of hit.pairs){const a=hit.a.map(BigInt),b=pair.b.map(BigInt),d=pair.c.map(BigInt);const shared=O(b).map(z=>dist(a,z)).filter(k=>O(d).map(z=>dist(a,z)).includes(k));if(shared.length!==2||shared.some(k=>!pair.labels.includes(String(k))))throw Error("witness");results.chosenPairs++}
if(BigInt(c.final.rad)<=BigInt(c.baseline.rad)&&c.final.K<c.baseline.K)results.sameRadiusImprovements++;
}
}
return results;
}
const fs=require('node:fs');console.log(JSON.stringify(review(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));

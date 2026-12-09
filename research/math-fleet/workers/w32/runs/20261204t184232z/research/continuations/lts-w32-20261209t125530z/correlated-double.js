function experiment(){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],norm=([x,y])=>x*x+y*y,key=z=>z.join(","),dist=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]),rot=([x,y])=>[-y,x],orbit=z=>[z,rot(z),[-z[0],-z[1]],[z[1],-z[0]]],rep=z=>orbit(z).find(a=>a[0]>0&&a[1]>=0),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
const out=[];
for(const big of [[101,109,113,137],[1009,1013,1021,1033]]){
const ps=[5,13,17,29,...big],Q=ps.reduce((a,b)=>a*BigInt(b),1n),gs=ps.map(p=>{for(let x=1;x*x<p;x++)for(let y=1;y*y<=p-x*x;y++)if(x*x+y*y===p)return [x,y];throw Error("prime")});
const full=(c,t,i)=>c===0?(i<4?(i>>1)===(t>>1):((i-4)>>1)===(t&1)):(i<4?(i&1)===(t>>1):(i&1)===(t&1));
const divides=(z,i,conj)=>{const [x,y]=mul(z,[gs[i][0],(conj?1:-1)*gs[i][1]]);return x%ps[i]===0&&y%ps[i]===0};
const valid=(z,c,t)=>norm(z)>0&&Math.abs(z[0]+z[1])%2===c&&4n*BigInt(norm(z))<Q&&ps.every((_,i)=>divides(z,i,false)===full(c,t,i)&&!divides(z,i,true));
function pool(c,t){
let g=[1,0];for(let i=0;i<8;i++)if(full(c,t,i))g=mul(g,gs[i]);
let zz=[];for(let x=-45;x<=45;x++)for(let y=-45;y<=45;y++){if(Math.abs(x+y)%2!==c)continue;const z=mul(g,[x,y]);if(z[0]>0&&z[1]>=0&&valid(z,c,t))zz.push(z)}
return zz.sort((a,b)=>norm(a)-norm(b)||a[0]-b[0]||a[1]-b[1]);
}
const pools=[0,1].map(c=>[0,1,2,3].map(t=>pool(c,t)));
const hits=[],stats={pairs:0,phaseMatches:0,integerPins:0,validPins:0};let maxPair=0;
for(let c=0;c<2;c++)for(let t=0;t<4;t++){
const pool=pools[c][t];for(let i=0;i<pool.length;i++)for(let j=0;j<i;j++){
const b=pool[i],cc=pool[j],D=norm(b)-norm(cc);if(!D)continue;stats.pairs++;
for(let s=0;s<4;s++){
const unshared=ps.map((_,k)=>k).filter(k=>full(c,t,k)&&!full(1-c,s,k));
for(const cp of orbit(cc)){
const dx=b[0]-cp[0],dy=b[1]-cp[1];if(!unshared.every(k=>dx%ps[k]===0&&dy%ps[k]===0))continue;stats.phaseMatches++;
const den=2n*BigInt(dx*dx+dy*dy),x=BigInt(D)*BigInt(dx-dy),y=BigInt(D)*BigInt(dx+dy);
if(x%den||y%den)continue;stats.integerPins++;const a=rep([Number(x/den),Number(y/den)]);if(!a||!valid(a,1-c,s))continue;
const L=new Set(orbit(b).map(z=>dist(a,z))),M=new Set(orbit(cc).map(z=>dist(a,z))),common=[...L].filter(z=>M.has(z));if(common.length!==2)throw Error("unexpected multiplicity "+common.length);
stats.validPins++;hits.push({c,t,s,a,b,cc,common});maxPair=Math.max(maxPair,norm(a),norm(b),norm(cc));
}
}
}
}
function evaluate(A){
const P=A.map(c=>c.flat().flatMap(orbit)),K=new Set(),pins=P.map(c=>c.map(()=>new Set()));let g=0,rad=0,over=[0,0,0,0,0],mixed=0;
if(new Set(P.flat().map(key)).size!==P[0].length+P[1].length)throw Error("disjoint");
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of A[c][t]){if(!valid(z,c,t))throw Error("valid");rad=Math.max(rad,norm(z))}
for(let i=0;i<P[0].length;i++)for(let j=0;j<P[1].length;j++){const v=dist(P[0][i],P[1][j]);if(!Number.isSafeInteger(v)||v<=0)throw Error("unsafe");K.add(v);g=gcd(g,v);pins[0][i].add(v);pins[1][j].add(v);mixed++}
for(let c=0;c<2;c++)for(const a of A[c].flat()){
const labs=A[1-c].flat().map(b=>new Set(orbit(b).map(z=>dist(a,z))));
for(let i=0;i<labs.length;i++)for(let j=0;j<i;j++){const n=[...labs[i]].filter(x=>labs[j].has(x)).length;over[n]++}
}
const sizes=pins.flat().map(s=>s.size);return {K:K.size,gcd:g,maxN:rad,mixed,over,pinDeficit:2*mixed-sizes.reduce((a,b)=>a+b,0),minPin:Math.min(...sizes),maxPin:Math.max(...sizes)};
}
const cases=[];
for(const count of [2,4,8]){
const initial=pools.map(c=>c.map(t=>t.slice(0,count))),A=[0,1].map(()=>[0,1,2,3].map(()=>[]));
const has=(c,t,z)=>A[c][t].some(w=>key(w)===key(z));
let accepted=0;const chosen=[];
for(const h of hits.slice().sort((u,v)=>Math.max(norm(u.a),norm(u.b),norm(u.cc))-Math.max(norm(v.a),norm(v.b),norm(v.cc)))){
const req=[[h.c,h.t,h.b],[h.c,h.t,h.cc],[1-h.c,h.s,h.a]],newReq=req.filter(([c,t,z])=>!has(c,t,z));if(!newReq.length)continue;
if(newReq.some(([c,t])=>A[c][t].length+newReq.filter(([cc,tt])=>c===cc&&t===tt).length>count))continue;
for(const [c,t,z] of newReq)A[c][t].push(z);chosen.push(h);accepted++;
}
for(let c=0;c<2;c++)for(let t=0;t<4;t++)for(const z of pools[c][t]){if(A[c][t].length===count)break;if(!has(c,t,z))A[c][t].push(z)}
cases.push({count,n:16*count,accepted,chosen,initial,A,baseline:evaluate(initial),final:evaluate(A)});
}
out.push({ps,gs,Q:String(Q),poolSizes:pools.map(c=>c.map(t=>t.length)),stats,maxPair,hits:hits.slice(0,100),hitsTruncated:hits.length>100,cases});
}
return out;
}
console.log(JSON.stringify(experiment(),null,2));

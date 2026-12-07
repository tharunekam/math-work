function replay(){
const assert=(x,m)=>{if(!x)throw Error(m)}, N=2**22, mod=x=>(x%N+N)%N;
let root=0;for(let m=2;m<N;m*=2){if((root*root-root+2)%(2*m)!==0)root+=m;assert((root*root-root+2)%(2*m)===0,"lift")}
const v=x=>{if(!x)throw Error("zero");let k=0;while(x%2===0){x/=2;k++}return k};
let seed=0x5e32da7b;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed/4294967296*n)};
const S={configurations:0,normChecks:0,sameSplitWedges:0,differentSplitWedges:0,mod8Checks:0,localCodeChecks:0,localCliqueChecks:0,labels:0,positiveLabelsCertified:0,configurationsCertified:0,newBeyondListedPriorTests:0,strictlyImprovedLabelBounds:0,terminalSumFreeCertificates:0,failures:0};
const allowed=(u,j,w)=>j===1?(w===u||w===(5*u)%8):j===2?w===(3*u)%8:w===(7*u)%8;
function clique(A,ok){let best=0;function rec(B,c){if(c>best)best=c;while(B.length&&c+B.length>best){let x=B[0];B=B.slice(1);rec(B.filter(y=>ok(x,y)),c+1)}}rec(A,0);return best}
function run(A){
 const n=A.length,R=A.map(([a,b])=>[mod(a+b*root),mod(a+b*(1-root))]),E=Array.from({length:n},()=>Array(n)),L=new Map,G=new Map,GS=new Map;
 let amin=Infinity,bmin=Infinity,K=0,D=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=A[i][0]-A[j][0],b=A[i][1]-A[j][1],d=a*a+a*b+2*b*b,dx=mod(R[j][0]-R[i][0]),dy=mod(R[j][1]-R[i][1]),l=v(dx),r=v(dy);assert(l+r===v(d),"norm");amin=Math.min(amin,l);bmin=Math.min(bmin,r);K=Math.max(K,l+r);D=Math.max(D,d);E[i][j]={d,l,r,dx};E[j][i]={d,l,r,dx:mod(-dx)};S.normChecks++}
 K-=amin+bmin;let unit=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const e=E[i][j],k=e.l+e.r-amin-bmin,u=e.d/2**(e.l+e.r)%8;for(const f of [e,E[j][i]]){f.k=k;f.u=u;f.a=e.l-amin}if(!L.has(e.d))L.set(e.d,{k,u,s:new Set,m:0,stars:new Map});const z=L.get(e.d);z.s.add(e.a);z.m++;for(const [x,y] of [[i,j],[j,i]]){if(!z.stars.has(x))z.stars.set(x,[]);z.stars.get(x).push(y)}if(!G.has(k))G.set(k,new Set);G.get(k).add(u);if(!GS.has(k))GS.set(k,new Set);GS.get(k).add(e.a);if(k===0)unit=Math.max(unit,e.d)}
 assert(unit>0&&L.get(unit).m<=n,"unit");
 const rare=[...L.values()].filter(z=>z.m<=n).length;
 const old=unit!==D||[...L.values()].some(z=>{const {k,s}=z,sl=K-k;if(k===0)return false;const gap=![...G.keys()].some(t=>t<k&&2*t>=k);if(GS.get(k).size===1||sl<=1&&(s.size<=2||gap))return true;if(sl<2)return false;const M=2**(Math.floor(sl/2)+1);return s.size*(M/4)*(n-Math.ceil(n/M))<=n});
 let cert=false;
 for(const [d,z] of L){const {k,u,s,m}=z;const J=[];for(let j=1;k+2*j<=K;j++)if([...(G.get(k+2*j)||[])].some(w=>allowed(u,j,w)))J.push(j);
 const ok=(a,b)=>G.has(k-Math.abs(a-b));const c=clique([...s].sort((a,b)=>a-b),ok),bound=c*2**J.length;
 assert(2*m<=n*bound,"global degree bound");S.labels++;
 const naive=s.size*2**Math.floor((K-k)/2);if(bound<naive)S.strictlyImprovedLabelBounds++;
 if(k>0&&bound<=2){assert(m<=n,"rare label");S.positiveLabelsCertified++;cert=true}
 if(k===K&&k>0&&c<=2){const delta=[...G.keys()].filter(t=>t<k).map(t=>k-t);if(!delta.some(a=>delta.some(b=>delta.includes(a+b))))S.terminalSumFreeCertificates++}
 for(const [i,ns] of z.stars){const groups=new Map;for(const j of ns){const a=E[i][j].a;if(!groups.has(a))groups.set(a,[]);groups.get(a).push(j)}
 const keys=[...groups.keys()];assert(keys.length<=c,"clique cardinal");S.localCliqueChecks++;
 for(let h=0;h<keys.length;h++)for(let t=h+1;t<keys.length;t++)assert(ok(keys[h],keys[t]),"split adjacency");
 for(const a of keys){const ns=groups.get(a),codes=new Set;for(const x of ns){const f=E[i][x],w=f.dx/2**f.l;assert(f.l+Math.max(0,...J)<22,"precision");const code=J.map(j=>Math.floor(w/2**j)%2).join("");assert(!codes.has(code),"code injectivity");codes.add(code);S.localCodeChecks++}assert(ns.length<=2**J.length,"binary budget")}
 for(let h=0;h<ns.length;h++)for(let t=h+1;t<ns.length;t++){const x=ns[h],y=ns[t],f=E[i][x],g=E[i][y],ch=E[x][y];if(f.a!==g.a){assert(ch.k===k-Math.abs(f.a-g.a),"unequal grade");S.differentSplitWedges++;continue}
 const u1=f.dx/2**f.l,u2=g.dx/2**g.l,j=v(Math.abs(u1-u2));assert(j>=1&&ch.k===k+2*j,"equal grade");assert(allowed(u,j,ch.u),"mod8 chord");assert(J.includes(j),"allowed level");S.sameSplitWedges++;S.mod8Checks++}
 }
 }
 if(cert){assert(rare>=2,"two rare");S.configurationsCertified++;if(!old)S.newBeyondListedPriorTests++}S.configurations++;
}
const grid=Array.from({length:12},(_,i)=>[i%4,Math.floor(i/4)]);for(let mask=0;mask<1<<grid.length;mask++){const A=grid.filter((_,i)=>mask>>i&1);if(A.length>=5&&A.length<=10)run(A)}
for(let t=0;t<10000;t++){const n=5+rand(24),A=[],seen=new Set;while(A.length<n){let a=rand(37)-18,b=rand(37)-18;if(t%4===1){a*=2;b*=2}if(t%4===2){a*=4;b*=2}if(t%4===3){a=2*a+A.length%2;b=2*b+A.length%2}const k=a+","+b;if(!seen.has(k)){seen.add(k);A.push([a,b])}}run(A)}
return S;
}
console.log(JSON.stringify(replay(),null,2));

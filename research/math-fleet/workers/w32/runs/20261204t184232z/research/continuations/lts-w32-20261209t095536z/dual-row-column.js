const experiment = function(){
const ps=[5,13,17,29,37,41,53,61,73,10009,10037,10061].map(BigInt);
const pi=ps.map(p=>{for(let x=1n;x*x<p;x++)for(let y=1n;y*y<=p-x*x;y++)if(x*x+y*y===p)return [x,y];throw Error("not split")});
const prod=xs=>xs.reduce((a,b)=>a*b,1n),q=prod(ps),mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],norm=([a,b])=>a*a+b*b,conj=([a,b])=>[a,-b],mod=(x,p)=>(x%p+p)%p;
const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};
const inv=(a,p)=>{a=mod(a,p);let [r,s,u,v]=[p,a,0n,1n];while(s){const k=r/s;[r,s,u,v]=[s,r-k*s,v,u-k*v]}if(r!==1n)throw Error("inv");return mod(u,p)};
const div=(a,b)=>{let [x,y]=mul(a,conj(b)),d=norm(b);if(x%d||y%d)throw Error("div");return [x/d,y/d]};
const res=(z,w,p)=>mod(z[0]-z[1]*w[0]*inv(w[1],p),p);
const rd=(x,d)=>x>=0n?(2n*x+d)/(2n*d):-rd(-x,d);
const masks=(miss)=>{
  let A=[],B=[];
  for(let i=0;i<3;i++){let s=[];for(let c=0;c<3;c++)if(c!==miss[i])s.push(3*i+c);
    for(let c=0;c<3;c++){let can=[0,1,2].filter(r=>r!==i&&r!==miss[3+c]);can.sort((r,t)=>Number(ps[3*r+c]-ps[3*t+c]));s.push(3*can[0]+c)}A.push(s.sort((a,b)=>a-b))}
  for(let j=0;j<3;j++){let s=[];for(let r=0;r<3;r++)if(r!==miss[3+j])s.push(3*r+j);
    for(let r=0;r<3;r++){let can=[0,1,2].filter(c=>c!==j&&c!==miss[r]);can.sort((c,t)=>Number(ps[3*r+c]-ps[3*r+t]));s.push(3*r+can[0])}B.push(s.sort((a,b)=>a-b))}
  return [A,B];
};
let best=null, bestScore=null, bestSum=null,bestMiss=null;
for(let k=0;k<729;k++){let t=k,miss=[];for(let j=0;j<6;j++){miss.push(t%3);t=Math.floor(t/3)}const M=masks(miss);let costs=[];
 for(let c=0;c<2;c++)for(let i=0;i<3;i++){let full=[0,1,2].map(j=>c===0?3*i+j:3*j+i);costs.push(prod([...full,...M[c][i]].map(j=>ps[j])))}
 let mx=costs.reduce((a,b)=>a>b?a:b),sm=costs.reduce((a,b)=>a+b,0n);if(bestScore===null||mx<bestScore||mx===bestScore&&sm<bestSum){best=M;bestScore=mx;bestSum=sm;bestMiss=miss}}
const plain=masks([2,2,2,2,2,2]); // cheapest compatible choices, fixed own pair
function pointSet(color,mode,quota){
 let out=[];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){
  let full=ps.map((_,l)=>l<9?(color===0?Math.floor(l/3)===i:l%3===i):l-9!==j);
  let sel=mode==="none"?[]:mode==="all"?[0,1,2,3,4,5,6,7,8]:(mode==="partial"?plain:best)[color][i];
  let g=[1n,0n],m=[1n,0n],u=[0n,0n],Z=prod(ps.filter((_,l)=>full[l])),F=prod(sel.map(l=>ps[l]));
  for(let l=0;l<ps.length;l++)g=mul(g,full[l]?[ps[l],0n]:color===0?pi[l]:conj(pi[l]));
  for(let l of sel){const p=ps[l],w=(color===0)!==full[l]?pi[l]:conj(pi[l]);let a=inv(res(div(g,w),w,p),p),t=mod((a-res(u,w,p))*inv(res(m,w,p),p),p);u=add(u,mul(m,[t,0n]));m=mul(m,w)}
  const L=mul(g,m),D=norm(L),z=mul(g,u),[a,b]=mul(z,conj(L)),o=sub(z,mul(L,[rd(a,D),rd(b,D)]));
  if(D!==q*Z*F)throw Error("norm");
  let candidates=[];
  for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){
   let v=add(o,mul(L,[BigInt(x),BigInt(y)]));if(mod(v[0]+v[1],2n)!==BigInt(color))continue;
   if(ps.some((p,l)=>(v[0]%p===0n&&v[1]%p===0n)!==full[l]))continue;candidates.push(v);
  }
  candidates.sort((a,b)=>{const d=norm(a)-norm(b);return d<0n?-1:d>0n?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:1});
  if(candidates.length<quota)throw Error("quota");for(const v of candidates.slice(0,quota))out.push({v,full,sel,i,j,Z,F})
 }
 return out;
}
let cases=[];
for(const mode of ["none","partial","optimized","all"])for(const quota of [2,4,8,16]){
 const A=pointSet(0,mode,quota),B=pointSet(1,mode,quota),n=A.length;
 if(new Set([...A,...B].map(a=>a.v.join(","))).size!==2*n)throw Error("duplicates");
 let K=new Set(),g=0n,both=0,shared=0,covered=0,minPin=n,maxN=0n,maxZF=0n,maxF=0n,pins=A.map(()=>new Set()),pins2=B.map(()=>new Set()),counts=new Map();
 for(const a of [...A,...B]){if(norm(a.v)>maxN)maxN=norm(a.v);if(a.Z*a.F>maxZF)maxZF=a.Z*a.F;if(a.F>maxF)maxF=a.F}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){const a=A[i],b=B[j],d=norm(sub(a.v,b.v));K.add(d);g=gcd(g,d);pins[i].add(d);pins2[j].add(d);counts.set(d,(counts.get(d)||0)+1);let x=false,y=false,s1=false,s2=false,c1=false,c2=false;
 for(let l=0;l<ps.length;l++){let p=ps[l],af=a.full[l],bf=b.full[l];if(af&&bf){if(d%(p*p))throw Error("shared");if(l<9)s1=true;else s2=true}
 if(af!==bf&&d%(p*p)===0n){if(af)x=true;else y=true;if(a.sel.includes(l)&&b.sel.includes(l)){if(af)c1=true;else c2=true}}}
 if(x&&y)both++;if(s1&&s2)shared++;if(c1&&c2)covered++;
 }
 if(shared!==n*n||mode!=="none"&&covered!==n*n||g!==1n)throw Error("certificate");
 minPin=Math.min(...[...pins,...pins2].map(s=>s.size));
 let stat={mode,quota,n,K:K.size,gcd:String(g),both,shared,covered,minPin,maxMultiplicity:Math.max(...counts.values()),maxN:String(maxN),maxZF:String(maxZF),maxF:String(maxF),radiusOverPeriod:Math.sqrt(Number(maxN))/Number(q)};
 cases.push({stat,A:A.map(a=>({xy:a.v.map(String),row:a.i,large:a.j,selected:a.sel})),B:B.map(a=>({xy:a.v.map(String),row:a.i,large:a.j,selected:a.sel}))})
}
return {q:String(q),primes:ps.map(String),generators:pi.map(z=>z.map(String)),search:{states:729,plain,best,bestMiss,bestScore:String(bestScore),bestSum:String(bestSum)},cases}
};
console.log(JSON.stringify(experiment(),null,2));

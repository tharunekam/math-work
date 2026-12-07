function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
// Enumerate all horizontal gaps in (L,U] having a pair above an already covered root height H.
// All calls keep U<2^52 and x+h<3,000,000. Horizontal gap arithmetic is exact.
function enumerateGapBand(L,U,H){
 function gap(x,h){return h*(3*x*(x+h)+h*h);}
 function xmax(V,h){
  const s=(4*V/h-h*h)/3;
  if(s<=0)return 0;
  let x=Math.max(0,Math.floor((Math.sqrt(s)-h)/2));
  while(gap(x+1,h)<=V)x++;
  while(x>0&&gap(x,h)>V)x--;
  return x;
 }
 if(!Number.isSafeInteger(L)||!Number.isSafeInteger(U)||U>=2**52||L<0||L>=U)throw Error("invalid gap band");
 const hmax=Math.round(Math.cbrt(U))+1, eligible=new Map(),edges=[];
 let hiPairs=0,totalPairs=0,selectedPairs=0,tripleGaps=0,maxMultiplicity=0;
 for(let h=1;h<=hmax;h++){
  const x0=Math.max(1,1+xmax(L,h),H-h+1),x1=xmax(U,h);
  if(x0>x1)continue;
  if(x1+h>=3000000)throw Error("root beyond factored-source precision range");
  for(let x=x0;x<=x1;x++){eligible.set(gap(x,h),null);hiPairs++;}
 }
 for(let h=1;h<=hmax;h++){
  const x0=xmax(L,h)+1,x1=xmax(U,h);if(x0>x1)continue;
  totalPairs+=x1-x0+1;if(!eligible.size)continue;
  let G=gap(x0,h),del=3*h*(2*x0+h+1);
  for(let x=x0;x<=x1;x++){
   let v=eligible.get(G);if(v!==undefined){if(v===null){v=[];eligible.set(G,v);}v.push([x,x+h]);selectedPairs++;}
   G+=del;del+=6*h;
  }
 }
 for(const [G,reps] of eligible){
  if(!reps||reps.length<1)throw Error("missing high pair");
  maxMultiplicity=Math.max(maxMultiplicity,reps.length);
  if(reps.length<3)continue;tripleGaps++;reps.sort((v,w)=>v[0]-w[0]);
  for(let i=0;i<reps.length;i++)for(let j=i+1;j<reps.length;j++)for(let k=j+1;k<reps.length;k++){
   const pts=[reps[i],reps[j],reps[k]];if(pts[2][1]<=H)continue;
   const pair=[...pts.map(v=>v[0]),...pts.map(v=>v[1])];if(new Set(pair).size!==6)continue;
   for(const [u,v] of pts)if(BigInt(v)**3n-BigInt(u)**3n!==BigInt(G))throw Error("inexact gap recovery");
   edges.push(pair);
  }
 }
 return {L,U,H,hiPairs,totalPairs,eligibleGaps:eligible.size,selectedPairs,tripleGaps,maxMultiplicity,edges};
}
function rationalCompletions(edges,maxQ,normalize){
 let H=0;for(const s of edges)for(const v of s)H=Math.max(H,v);
 const ps=primeList(Math.max(maxQ,Math.ceil(Math.sqrt(3)*H)+1)),factorCache=new Map();
 function factor(n){
  if(factorCache.has(n))return factorCache.get(n);
  let v=n,out=[];
  for(const p of ps){if(p*p>v)break;if(v%p)continue;let e=0;do{v/=p;e++;}while(v%p===0);out.push([p,e]);}
  if(v>1)out.push([v,1]);factorCache.set(n,out);return out;
 }
 const cubes=Array.from({length:maxQ+1},(_,q)=>BigInt(q)**3n),sq=Array.from({length:64},(_,i)=>Array.from({length:64},(_,j)=>j*j%64).includes(i));
 const summary={raw_input:edges.length,primitive_normalization:normalize,max_q:maxQ,strips:0,strip_denominators:0,divisors:0,positive_pairs:0,old_columns:0,nonold_positive:[],missing_old:0};
 const done=new Set();
 for(const edge of edges){
  let s=edge;if(normalize){const g=s.reduce(gcdNumber);s=s.map(v=>v/g);const id=s.join(",");if(done.has(id))continue;done.add(id);}
  const [a,b,c,d,e,f]=s,D=BigInt(b)**3n-BigInt(a)**3n,E=BigInt(c)**3n-BigInt(a)**3n;
  if(BigInt(e)**3n-BigInt(d)**3n!==D||BigInt(f)**3n-BigInt(d)**3n!==E)throw Error("non-strip");
  const ds=[...factor(b-a),...factor(b*b+a*b+a*a)];
  summary.strips++;
  for(let q=1;q<=maxQ;q++){
   summary.strip_denominators++;
   const fac=new Map();
   for(const [p,n] of ds)fac.set(p,(fac.get(p)||0)+n);
   for(const [p,n] of factor(q))fac.set(p,(fac.get(p)||0)+3*n);
   const G=BigInt(D)*cubes[q],F=BigInt(E)*cubes[q],cap=Number(rootFloor(G-1n,3));
   const hs=[1];
   for(const [p,n] of fac){
    const count=hs.length;
    for(let j=0;j<count;j++){let v=hs[j];for(let l=0;l<n;l++){v*=p;if(v>cap)break;hs.push(v);}}
   }
   let old=0;
   for(const h of hs){
    if(h>cap)continue;summary.divisors++;
    const H=BigInt(h),v=4n*(G/H)-H*H;
    if(v%3n)continue;const t=v/3n;
    if(!sq[Number(t%64n)])continue;
    const r=rootFloor(t,2);if(r*r!==t||r<=H||(r-H)%2n)continue;
    const x=(r-H)/2n,y=x+H;summary.positive_pairs++;
    if(y**3n-x**3n!==G)throw Error("first gap");
    const zc=x**3n+F,z=rootFloor(zc,3);if(z**3n!==zc)continue;
    if((x===BigInt(a*q)&&y===BigInt(b*q)&&z===BigInt(c*q))||(x===BigInt(d*q)&&y===BigInt(e*q)&&z===BigInt(f*q))){old++;continue;}
    const u=[x,y,z],Q=BigInt(q),uniq=new Set(s.map(v=>BigInt(v)*Q).concat(u)).size;
    summary.nonold_positive.push({s,q,roots:u.map(String),distinct:uniq,reduced:gcdBig(Q,u.reduce(gcdBig))===1n});
   }
   summary.old_columns+=old;if(old!==2)summary.missing_old++;
  }
 }
 return summary;
}
const [stopArg,startArg,stepArg] = process.argv.slice(2);
const U=Number(stopArg||1e13),cutoff=100000,start=Number(startArg||0),step=Number(stepArg||5e10);
const all=[],coverage=[];const total={};for(let l=start;l<U;l+=step){const r=enumerateGapBand(l,Math.min(U,l+step),cutoff);all.push(...r.edges);const {edges,...short}=r;coverage.push({...short,strips:edges.length});for(const k of ['hiPairs','totalPairs','eligibleGaps','selectedPairs','tripleGaps','maxMultiplicity'])total[k]=k==='maxMultiplicity'?Math.max(total[k]||0,r[k]):(total[k]||0)+r[k];}
const result={min_G:start+1,max_G:U,cutoff,total,exceptional_strips:all.length,xy:rationalCompletions(all,1,false),xz:rationalCompletions(all.map(s=>[s[0],s[2],s[1],s[3],s[5],s[4]]),1,false)};
console.log(JSON.stringify(result,null,2));

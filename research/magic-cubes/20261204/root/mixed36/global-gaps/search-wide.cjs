function gcdNumber(a,b) { while (b) [a,b]=[b,a%b]; return a; }
function gcdBig(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;}
function rootFloor(n,k){
  if(n<0n)throw Error("negative radicand");if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/k)),K=BigInt(k);
  while(true){let y=((K-1n)*x+n/x**(K-1n))/K;if(y>=x)return x;x=y;}
}
function primeList(max){
 const flags=new Uint8Array(max+1),pr=[];for(let n=2;n<=max;n++)if(!flags[n]){pr.push(n);for(let k=n*n;k<=max;k+=n)flags[k]=1;}return pr;}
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
function fastGapBand(L,U,H){
 function gap(x,h){return h*(3*x*(x+h)+h*h);}
 function xmax(V,h){const d=(4*V/h-h*h)/3;if(d<=0)return 0;let x=Math.max(0,Math.floor((Math.sqrt(d)-h)/2));while(gap(x+1,h)<=V)x++;while(x>0&&gap(x,h)>V)x--;return x;}
 if(!Number.isSafeInteger(L)||!Number.isSafeInteger(U)||L<0||L>=U||U>1e15)throw Error("invalid bounds");
 const m=new Map(),edges=[],hmax=Math.round(Math.cbrt(U))+1,hi=new Int32Array(hmax+1),lo=new Int32Array(hmax+1);
 let hiPairs=0,lowPairs=0,selectedLow=0,tripleGaps=0,maxMultiplicity=0;
 // Store only h until the full gap has at least three representations. Recover x uniquely from h,G.
 function append(G,h,prev){if(typeof prev==='number')m.set(G,[prev,h]);else prev.push(h);}
 for(let h=1;h<=hmax;h++){const a=xmax(L,h)+1,b=xmax(U,h);hi[h]=b;lo[h]=a;
  const s=Math.max(a,H-h+1);if(s>b)continue;hiPairs+=b-s+1;let v=gap(s,h),inc=3*h*(2*s+h+1);
  for(let x=s;x<=b;x++){const old=m.get(v);if(old===undefined)m.set(v,h);else append(v,h,old);v+=inc;inc+=6*h;}
 }
 for(let h=1;h<=hmax;h++){const a=lo[h],b=Math.min(hi[h],H-h);if(a>b)continue;lowPairs+=b-a+1;if(!m.size)continue;let v=gap(a,h),inc=3*h*(2*a+h+1);
  for(let x=a;x<=b;x++){const old=m.get(v);if(old!==undefined){append(v,h,old);selectedLow++;}v+=inc;inc+=6*h;}
 }
 for(const [G,hs] of m){if(typeof hs==='number'){if(!maxMultiplicity)maxMultiplicity=1;continue;}maxMultiplicity=Math.max(maxMultiplicity,hs.length);if(hs.length<3)continue;tripleGaps++;
  const pts=hs.map(h=>{const x=xmax(G,h);if(BigInt(x+h)**3n-BigInt(x)**3n!==BigInt(G))throw Error("invalid representation");return [x,x+h];}).sort((a,b)=>a[0]-b[0]);
  for(let i=0;i<pts.length;i++)for(let j=i+1;j<pts.length;j++)for(let k=j+1;k<pts.length;k++){if(pts[k][1]<=H)continue;const e=[pts[i][0],pts[j][0],pts[k][0],pts[i][1],pts[j][1],pts[k][1]];if(new Set(e).size===6)edges.push(e);}
 }return {L,U,H,hiPairs,totalPairs:hiPairs+lowPairs,eligibleGaps:m.size,selectedPairs:hiPairs+selectedLow,tripleGaps,maxMultiplicity,edges};
}
function upperCount(limit,H){
 let h=0,pairs=0,high=0,largest=0;
 const gap=(v,c)=>c*(3*v*(v-c)+c*c);
 for(let v=2;;v++){while(h>v-1||h&&gap(v,h)>limit)h--;while(h<v-1&&gap(v,h+1)<=limit)h++;if(!h)break;pairs+=h;if(v>H)high+=h;largest=v;}
 return {pairs,high,largest};
}
function summariseBands(bands,L,U,H){
 const all=bands.flatMap(r=>r.edges),total={};let next=L;
 for(const r of bands){if(r.L!==next||r.H!==H)throw Error("band gap");next=r.U;for(const k of ["hiPairs","totalPairs","eligibleGaps","selectedPairs","tripleGaps","maxMultiplicity"])total[k]=k==="maxMultiplicity"?Math.max(total[k]||0,r[k]):(total[k]||0)+r[k];}
 if(next!==U)throw Error("last band");
 const lower=upperCount(L,H),upper=upperCount(U,H);
 if(upper.pairs-lower.pairs!==total.totalPairs||upper.high-lower.high!==total.hiPairs)throw Error("independent row-wise enumeration mismatch");
 const xy=rationalCompletions(all,1,false),xz=rationalCompletions(all.map(s=>[s[0],s[2],s[1],s[3],s[5],s[4]]),1,false);
 return {start_exclusive:L,stop_inclusive:U,already_covered_height:H,total,strip_count:all.length,xy,xz};
}
if(typeof require!=="undefined" && require.main===module){const [a,b,c,H]=process.argv.slice(2).map(Number);if(!Number.isSafeInteger(c)||c<1||!Number.isInteger(H)||H<1)throw Error("usage: node search-wide.cjs START_EXCLUSIVE END_INCLUSIVE BAND_WIDTH COVERED_HEIGHT");const out=[];for(let l=a;l<b;l+=c)out.push(fastGapBand(l,Math.min(b,l+c),H));console.log(JSON.stringify(summariseBands(out,a,b,H),null,2));}

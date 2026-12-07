function sortedPairs(U){
 const cap=BigInt(U),sets=new Map();let count=0;
 for(let y=2;BigInt(y)**3n-BigInt(y-1)**3n<=cap;y++){
  const y3=BigInt(y)**3n;
  for(let x=y-1;x>=1;x--){const g=y3-BigInt(x)**3n;if(g>cap)break;
   const k=Number(g);if(!sets.has(k))sets.set(k,[]);sets.get(k).push([x,y]);count++;
  }
 }return {sets,count};
}
function candidateOracle(sets,L,U,H){
 const rows=[];let high=0,total=0,eligible=0,selected=0,m3=0,max=0;
 for(const [g,pairs] of sets){if(g<=L||g>U)continue;total+=pairs.length;
  const nh=pairs.filter(p=>p[1]>H).length;high+=nh;if(!nh)continue;
  eligible++;selected+=pairs.length;max=Math.max(max,pairs.length);if(pairs.length>2)m3++;
  for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++)for(let k=j+1;k<pairs.length;k++){
    const trip=[pairs[i],pairs[j],pairs[k]].sort((a,b)=>a[0]-b[0]);
    const raw=trip.map(p=>p[0]).concat(trip.map(p=>p[1]));
    if(new Set(raw).size===6&&trip.some(p=>p[1]>H))rows.push(raw);
  }
 }return {L,U,H,hiPairs:high,totalPairs:total,eligibleGaps:eligible,selectedPairs:selected,tripleGaps:m3,maxMultiplicity:max,edges:rows.sort((a,b)=>a.join(',').localeCompare(b.join(',')))};
}
function cubeRoot(n){if(n<2n)return n;let a=1n<<BigInt((n.toString(2).length+2)/3|0);for(;;){const b=(2n*a+n/(a*a))/3n;if(b>=a)return a;a=b;}}
function recoverG(G){
 const q=BigInt(G),res=[];
 for(let y=2;3n*BigInt(y)*(BigInt(y)-1n)+1n<=q;y++){
  const z=BigInt(y)**3n-q;if(z<=0n)continue;const x=cubeRoot(z);if(x**3n===z)res.push([Number(x),y]);
 }return res;
}
function isqrt(n){
 if(n<0n)throw Error('negative');
 if(n<2n)return n;
 let z=1n<<BigInt((n.toString(2).length+1)>>1);
 for(;;){const t=(z+n/z)>>1n;if(t>=z)return z;z=t;}
}
function countAt(bound,cutoff){
 const U=BigInt(bound),H=BigInt(cutoff);let pairs=0n,above=0n,largest=0n;
 for(let h=1n;(h+1n)**3n-1n<=U;h++){
  // h(3x²+3hx+h²)<=U iff (2x+h)² <= (4 floor(U/h)-h²)/3.
  const q=U/h, r=isqrt((4n*q-h*h)/3n), x=(r-h)>>1n;
  if(x<1n)throw Error('empty real span');
  pairs+=x;
  const low=H>h?H-h:0n;if(x>low)above+=x-low;
  if(x+h>largest)largest=x+h;
 }
 return {upper:String(U),pairs:Number(pairs),above:Number(above),largest:Number(largest)};
}
function packetCounts(){const records=[];let last=countAt(0n,100000);
 for(let j=0;j<100;j++){const next=countAt(BigInt(j+1)*10n**13n,100000);
 records.push({j,L:last.upper,U:next.upper,pairs:next.pairs-last.pairs,above:next.above-last.above,
    cumulative_pairs:next.pairs,cumulative_above:next.above,maximum_upper_root:next.largest});last=next;}return records;}
function checkSmall(wide,original,atlas,close){
 const {sets}=sortedPairs(950000),rank=v=>v.join(',');
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const bands=[[0,500000,30],[1729,918273,127],[499999,500001,29],[0,7,1],[7,8,1],
   [3366,3367,33],[3366,3367,34],[3367,3368,1],[3366,3368,14],[300000,400000,800]];
 const checks=bands.map(([l,u,h])=>{
   const oracle=candidateOracle(sets,l,u,h),got=wide(l,u,h),prior=original(l,u,h);
   for(const obj of [got,prior]){
    obj.edges.sort((a,b)=>rank(a).localeCompare(rank(b)));if(!eq(oracle,obj))throw Error('band mismatch '+JSON.stringify({oracle,obj}));
   }
   return oracle;
 });
 const literal=candidateOracle(sets,0,500000,30).edges, rows=atlas(410,17,0,17).edges;
 const subset=rows.filter(s=>s[5]>30&&BigInt(s[3])**3n-BigInt(s[0])**3n<=500000n).sort((a,b)=>rank(a).localeCompare(rank(b)));
 if(!eq(literal,subset))throw Error('atlas mismatch');
 const triples=[[2,15,2],[9,16,9],[33,34,33]];
 const positions=[];
 for(const k of [0,1,2]){
  const input=triples.filter((_,i)=>i!==k).flat(), result=close([input],1,false);
  if(result.old_columns!==2||result.nonold_positive.length!==1||!eq(result.nonold_positive[0].roots,triples[k].map(String)))throw Error('closure positional oracle');
  positions.push({third_position:['before','between','after'][k],input,additional:result.nonold_positive[0]});
 }
 const known=[71043164647,81843882211].map(g=>({gap:g,pairs:recoverG(g)}));
 for(const v of known){const wideBand=wide(v.gap-1,v.gap,0);
  const expected=v.pairs.map(x=>x[0]).concat(v.pairs.map(x=>x[1]));if(v.pairs.length!==3||wideBand.edges.length!==1||!eq(expected,wideBand.edges[0]))throw Error('single-gap oracle');}
 return {small_cases:checks,atlas_height:410,atlas_modulus:17,atlas_filtered_strips:subset.length,
         deliberate_repeated_coordinate_closure_controls:positions,individual_large_gap_oracles:known};
}
function directClose(s) {
 const [a,b,c,d,e,f]=s.map(BigInt),D=b**3n-a**3n,E=c**3n-a**3n,found=[];
 if(D!==e**3n-d**3n||E!==f**3n-d**3n)throw Error('not a strip');
 let divisors=0,positive=0;
 for(let h=1n;h**3n<D;h++) {
  if(D%h)continue;divisors++;
  // Solve 3h x²+3h² x+h³−D=0 using the full integer quadratic discriminant.
  const qa=3n*h,qb=qa*h,qc=h**3n-D,dis=qb**2n-4n*qa*qc;
  const r=isqrt(dis);if(r*r!==dis||r<=qb||(r-qb)%(2n*qa))continue;
  const x=(r-qb)/(2n*qa),y=x+h;positive++;if(y**3n-x**3n!==D)throw Error('quadratic');
  const z3=x**3n+E,z=cubeRoot(z3);if(z**3n===z3)found.push([x,y,z].map(Number).join(','));
 }
 return {perpendicular_gap:String(D),other_gap:String(E),divisors,positive,found:found.sort()};
}
function testWidePivots(close){
 const results=[];
 for(const [raw,k] of [[[784,8137,153886,4151,8480,153887],24],[[4632,16722,165170,5659,16819,165171],23]]){
  const edge=raw.map(x=>x*k);
  for(const pivot of ['xy','xz']){
    const s=pivot==='xy'?edge:[edge[0],edge[2],edge[1],edge[3],edge[5],edge[4]];
    const oracle=directClose(s),v=close([s],1,false);
    const real=[s.slice(0,3).join(','),s.slice(3).join(','),...v.nonold_positive.map(x=>x.roots.join(','))].sort();
    if(v.missing_old||v.old_columns!==2||v.divisors!==oracle.divisors||v.positive_pairs!==oracle.positive||
       JSON.stringify(real)!==JSON.stringify(oracle.found))throw Error('scaled closure mismatch');
    results.push({strip:edge,pivot,axis_gap:String(BigInt(edge[3])**3n-BigInt(edge[0])**3n),...oracle});
  }
 }return results;
}

const fs=require('node:fs');
const [wideFile,legacyFile,atlasFile]=process.argv.slice(2);
if(!wideFile||!legacyFile||!atlasFile)throw Error('supply search-wide.cjs, global-gaps/search.cjs and atlas100000/search.cjs');
function source(file,stop){const text=fs.readFileSync(file,'utf8');if(!stop)return text;
 if(!text.includes(stop))throw Error('CLI boundary absent');return text.split(stop)[0];}
function exposed(text,expression){return Function('require','module',text+';return '+expression)(undefined,undefined);}
const [wide,close]=exposed(source(wideFile),'[fastGapBand,rationalCompletions]');
const old=exposed(source(legacyFile,'const [stopArg'),'enumerateGapBand');
const atlas=exposed(source(atlasFile,'const fs = require'),'gapEdges');
const small=checkSmall(wide,old,atlas,close), scaled=testWidePivots(close);
console.log(JSON.stringify({small,scaled},null,2));

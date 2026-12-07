import {readFileSync,writeFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
const folder=dirname(fileURLToPath(import.meta.url));
function loadTriangles(lean) {
 const models=new Map();
 for(const m of lean.matchAll(/⟨(\d+),(\d+),(\d+),\[([^\]]+)\],\[((?:\([-0-9]+,[-0-9]+\),?)+)\]⟩/g)){
  const points=[...m[5].matchAll(/\((-?\d+),(-?\d+)\)/g)].map(row=>[Number(row[1]),Number(row[2])]);if(points.length!==13)throw Error('missing coordinates');
  models.set(+m[1],points);
 }if(models.size!==322)throw Error('triangular model inventory');return models;
}
function checkPage(decision,binding,physical,permutations,models,A) {
 const rows=[...decision.matchAll(/def row(\d+) : Table :=\s*⟨(\d+),(\d+),(\[[^\]]*\]),(\[[^\]]*\]),(\[[^\]]*\]),\s*(\[[^\]]*\])⟩/g)];
 const cases=[...binding.matchAll(/def geometry(\d+) : Erdos132\.IntegralAnchor\.Datum := ⟨(-?\d+),\s*(-?\d+),/g)];
 const L=[...binding.matchAll(/def labels(\d+) : List Erdos132\.IntegralAnchor\.Coeff := \[([^)]+(?:\)[^\]]*)?)\]/g)];
 const words=[...physical.matchAll(/theorem row(\d+)_three\s[\s\S]*?x \(colour \(k:=(\d+)\) (0x[0-9a-f]+) i j\)/g)];
 if([rows,cases,L,words,permutations].some(v=>v.length!==5))throw Error('page inventory');
 const array=s=>s.slice(1,-1).split(',').filter(Boolean).map(BigInt);
 const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1],scale=(a,x)=>[BigInt(a)*x[0],BigInt(a)*x[1]],add=(x,y)=>[x[0]+y[0],x[1]+y[1]];
 for(let u=0;u<5;u++){
  const row=rows[u],c=cases[u],label=L[u],old=words[u],certificate=permutations[u];
  if(c[1]!==row[1]||label[1]!==row[1]||old[1]!==row[1]||row[2]!==old[2]||+row[1]!==certificate.id)throw Error('mismatched chart');
  const n=+row[3],mat=array(row[4]).map(t=>Array.from({length:9+n},(_,j)=>Number((t>>BigInt(4*j))&15n))),cert=array(row[7]);
  const T=BigInt(c[2]),C=BigInt(c[3]),values=[...label[2].matchAll(/\((-?\d+),(-?\d+)\)/g)].map(v=>[BigInt(v[1]),BigInt(v[2])]);
  const times=(x,y)=>[x[0]*y[0]+C*x[1]*y[1],x[0]*y[1]+x[1]*y[0]+T*x[1]*y[1]];
  let word=BigInt(old[3]);
  for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){const digit=Number(word&7n);word>>=3n;if(digit>=+old[2]||digit!==mat[a][b])throw Error('old word');A.old_edges++;}
  if(word)throw Error('old word too long');
  const witness=new Map(certificate.quartets.map(([pos,shape,p])=>[pos,[shape,BigInt('0x'+p)]]));if(witness.size!==certificate.quartets.length)throw Error('duplicate quartet');
  let pos=0,hits=0;
  for(let l=0;l<n;l++)for(let k=0;k<l;k++)for(let j=0;j<k;j++)for(let i=0;i<j;i++,pos++){
   A.quartets++;const sites=[0,1,2,3,4,5,6,7,8,9+i,9+j,9+k,9+l],high=Number((cert[pos>>5]>>BigInt(13*(pos%32)+12))&1n);
   if(high){if(witness.has(pos))throw Error('spurious quartet');const found=new Set();for(let b=1;b<13&&found.size<=7;b++)for(let a=0;a<b;a++)found.add(mat[sites[a]][sites[b]]);
    if(found.size<=7)throw Error('skipped a feasible quartet');continue;}
   const h=witness.get(pos);if(!h)throw Error('missing feasible quartet');const [orbit,permutation]=h,model=models.get(orbit);
   if(!model&&orbit!==151)throw Error('unknown target');
   const map=Array.from({length:13},(_,s)=>Number((permutation>>BigInt(4*s))&15n));
   if(new Set(map).size!==13||map.some(v=>v>12)||permutation>>52n)throw Error('not a permutation');
   hits++;A.compatible++;const table=new Map(),freq=new Map();
   for(let a=0;a<13;a++)for(let b=a+1;b<13;b++){const val=mat[sites[a]][sites[b]],x=values[val];freq.set(val,(freq.get(val)||0)+1);
    let d;if(model){const h=model[map[a]][0]-model[map[b]][0],k=model[map[a]][1]-model[map[b]][1];d=h*h+h*k+k*k;}
    else{const v=map[a],w=map[b];d=v===12||w===12?2:Math.min(Math.abs(v-w),12-Math.abs(v-w));}
    if(table.has(d)&&!eq(table.get(d),x))throw Error('two distinct squared coefficients on one target distance');
    table.set(d,x);A.squared_edges++;}
   const rare=[...freq.values()].filter(v=>v<=13).length;if(freq.size>7||table.size!==freq.size||rare<3)throw Error('distance census');
   const prev=A.by_model[orbit];if(prev&&prev.rare!==rare)throw Error('changed rare value');A.by_model[orbit]={indexed_quartets:(prev?.indexed_quartets||0)+1,rare};
   if(model){A.triangular++;const [e,v]=table.entries().next().value;if(!(e>0)||eq(v,[0n,0n]))throw Error('zero reference length');
    for(const [d,x] of table)if(!eq(scale(e,x),scale(d,v)))throw Error('projective equality failed '+row[1]+' '+pos+' '+orbit);}
   else{A.dodecagons++;const q=table.get(2),x=table.get(1),y=table.get(5);if(table.size!==6||eq(q,[0n,0n]))throw Error('dodecagon palette');
    for(const [r,v] of [[3,2],[4,3],[6,4]])if(!eq(table.get(r),scale(v,q)))throw Error('different regular chord');
    if(eq(x,y)||!eq(add(x,y),scale(4,q))||!eq(times(x,y),times(q,q)))throw Error('quadratic regular chords');}
  }
  if(hits!==witness.size)throw Error('extraneous colex index');
 }
}
function conclusion(A) {
 const distinct_by_rare_count={};for(const x of Object.values(A.by_model))distinct_by_rare_count[x.rare]=(distinct_by_rare_count[x.rare]||0)+1;
 const missing=Array.from({length:325},(_,j)=>j).filter(j=>!A.by_model[j]);
 if(A.quartets!==243492||A.compatible!==42811||A.triangular!==42802||A.dodecagons!==9||A.squared_edges!==3339258||A.old_edges!==16920||distinct_by_rare_count[3]!==69||distinct_by_rare_count[4]!==214||distinct_by_rare_count[5]!==40||missing.join(',')!=='213,214')throw Error('aggregate');
 return {status:'PASS',...A,missing_reference_orbits:missing,distinct_by_rare_count};
}

const read=(name)=>readFileSync(join(folder,name),'utf8');
const maps=Array.from({length:10},(_,k)=>read('maps-'+String(k).padStart(2,'0')+'.jsonl').trim().split('\n').map(JSON.parse)).flat();
const models=loadTriangles(read('TriangularWordCatalogue.lean'));
const A={quartets:0,compatible:0,triangular:0,dodecagons:0,squared_edges:0,old_edges:0,by_model:{}};
for(let j=0;j<94;j++){const s=String(j).padStart(2,'0');
 checkPage(read('../NineQuartetPage'+s+'.lean'),read('../NineBindingPage'+s+'.lean'),read('../NinePhysicalPage'+s+'.lean'),maps.slice(j*5,j*5+5),models,A);}
console.log(JSON.stringify(conclusion(A)));

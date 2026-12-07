import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {LP, endpoints, greedyRays, jointData} from './search-price-portfolios.mjs';
import {dictionary, independentGreedyRays} from './independent-price-game.mjs';
import {fieldPrice, hybridData, restrictTight} from './schur-price-game.mjs';
import {worstNegativeDirection} from './worst-negative-direction.mjs';

function components(matrix) {
  const seen=new Set(), result=[];
  for(let start=0;start<matrix.length;start++){
    if(seen.has(start))continue;
    const vertices=[start];
    seen.add(start);
    for(let k=0;k<vertices.length;k++)for(let j=0;j<matrix.length;j++){
      if(!seen.has(j)&&matrix[vertices[k]][j]<0n){vertices.push(j);seen.add(j);}
    }
    result.push(vertices);
  }
  return result.sort((a,b)=>b.length-a.length);
}

// On a large negative component, sampling may find a genuine counterexample.
// An unsolved component always produces "unknown", never a positive verdict.
function separate(matrix,masses) {
  let unknown=false,best=null,bestNumerator=0n,bestDenominator=1n;
  function inspect(vertices){
    const block=vertices.map(i=>vertices.map(j=>matrix[i][j]));
    const negative=worstNegativeDirection(block,vertices.map(i=>masses[i]));
    if(!negative)return;
    const w=Array(masses.length).fill(0n);
    vertices.forEach((v,k)=>{w[v]=negative[k];});
    const value=-w.reduce((s,x,i)=>s+x*w.reduce((t,y,j)=>t+y*matrix[i][j],0n),0n);
    const mass=w.reduce((s,x,i)=>s+x*BigInt(masses[i]),0n),square=mass*mass;
    if(value*bestDenominator>bestNumerator*square){
      best=w;bestNumerator=value;bestDenominator=square;
    }
  }
  for(const group of components(matrix)){
    if(group.length<=14){inspect(group);continue;}
    unknown=true;
    const norm=(i,j)=>Number(matrix[i][j])/(masses[i]*masses[j]);
    const pairs=group.flatMap((i,r)=>group.slice(0,r).filter(j=>matrix[i][j]<0n).map(j=>[i,j,norm(i,j)]));
    pairs.sort((a,b)=>a[2]-b[2]);
    const used=new Set();
    for(const [i,j] of pairs.slice(0,4)){
      const others=group.filter(v=>v!==i&&v!==j);
      others.sort((a,b)=>Math.min(norm(i,a),norm(j,a))-Math.min(norm(i,b),norm(j,b)));
      const subset=[i,j,...others.slice(0,10)].sort((a,b)=>a-b),key=subset.join(',');
      if(used.has(key))continue;
      used.add(key);
      inspect(subset);
      if(best)break;
    }
  }
  return best||(unknown?'unknown':null);
}

function abs(x){return x<0n?-x:x;}
function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}

// Preserve near-active exact mixed equalities before testing any rounded lottery.
function integerWeights(choices, gap, size, scale) {
  const floating=choices.map(x=>x[1]);
  const rounded=floating.map(x=>BigInt(Math.round(x*scale)));
  const equations=[];
  for(let i=0;i<size;i++)for(let j=0;j<=i;j++){
    const row=choices.map(([column])=>gap(column,i,j));
    const max=Math.max(...row.map(x=>Math.abs(Number(x))));
    if(!max)continue;
    const residual=Math.abs(row.reduce((s,x,k)=>s+Number(x)/max*floating[k],0));
    if(residual<2e-6)equations.push([residual,row]);
  }
  equations.sort((a,b)=>a[0]-b[0]);
  const pivots=[],basis=[];
  for(const [,input] of equations){
    if(pivots.length===choices.length-1)break;
    let row=input.slice();
    for(let i=0;i<pivots.length;i++){
      const p=pivots[i],v=row[p];
      if(!v)continue;
      const d=basis[i][p];
      row=row.map((x,k)=>d*x-v*basis[i][k]);
      const common=row.reduce(gcd,0n);
      if(common>1n)row=row.map(x=>x/common);
    }
    const index=row.findIndex(x=>x!==0n);
    if(index>=0){pivots.push(index);basis.push(row);}
  }
  let result=rounded.slice();
  for(const p of pivots)result[p]=0n;
  for(let i=pivots.length-1;i>=0;i--){
    const p=pivots[i],d=basis[i][p],v=-basis[i].reduce((s,x,j)=>s+x*result[j],0n);
    const factor=abs(d)/gcd(v,d);
    result=result.map(x=>x*factor);
    result[p]=v*factor/d;
  }
  if(result.some(x=>x<0n)||result.every(x=>x===0n))result=rounded;
  const common=result.reduce(gcd,0n)||1n;
  return result.map(x=>x/common);
}

/**
 * Price selector lotteries on a finite physical hull from either 12-site Vega16 support.
 * adjacency is the 16-entry array of original neighbor masks. Each vertices[i] is
 * an integral, nonnegative capacity ray in the order of the 12 physical sites.
 * A positive result contains exact integer endpoint tables ready for independent replay.
 */
export function pricePrincipalRegion(adjacency, sites, vertices, options={}) {
  if(sites.length!==12||new Set(sites).size!==12||vertices.length===0)throw Error('expected a 12-site physical hull');
  const size=vertices.length;
  const masses=vertices.map(v=>{
    if(v.length!==12||v.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid integral capacity ray');
    const s=v.reduce((a,b)=>a+b,0);
    if(!Number.isSafeInteger(s)||s<=0)throw Error('invalid ray mass');
    return s;
  });
  const nb=sites.map(i=>sites.reduce((s,j,k)=>s|(((adjacency[i]>>j)&1)<<k),0));
  const helpers={dictionary,grall:independentGreedyRays,gr:greedyRays,jp:jointData,ep:endpoints};
  const data=restrictTight(hybridData({sites,vertices},adjacency,helpers,7561,options.cap??50));
  const {H,dot,R}=data;
  const occupancy=H.map((choices,i)=>choices.map(choice=>{
    const mask=Math.floor(choice.code/13),pivot=choice.code%13;
    const y=vertices[i].map((v,k)=>2*v*((mask>>k)&1));
    if(pivot<12)y[pivot]=masses[i]-y.reduce((a,b)=>a+b,0);
    if(y.some((x,k)=>!Number.isSafeInteger(x)||x<0||x>2*vertices[i][k])||y.reduce((a,b)=>a+b,0)!==masses[i])throw Error('physical selector box');
    const d=nb.map(mask=>y.reduce((s,x,k)=>s+x*((mask>>k)&1),0));
    return [y,d];
  }));
  function gap(column,i,j) {
    const y=occupancy[i][column[i]][0],d=occupancy[j][column[j]][1];
    const energy=y.reduce((s,x,k)=>s+BigInt(x)*BigInt(d[k]),0n);
    return 4n*BigInt(masses[i])*BigInt(masses[j])-25n*energy;
  }
  const columns=[],columnKeys=new Set(),rows=[],rowKeys=new Set();
  function addColumn(column){
    const k=column.join(',');
    if(columnKeys.has(k))return false;
    columnKeys.add(k);columns.push(column);return true;
  }
  function addRow(pairs){
    const k=pairs.map(([i,j,w])=>i+','+j+','+w.toFixed(11)).join(':');
    if(rowKeys.has(k))return false;
    rowKeys.add(k);rows.push(pairs);return true;
  }
  const F=(c,i,j)=>25*dot(H[i][c[i]].x,H[j][c[j]].d);
  const value=(c,row)=>row.reduce((s,[i,j,w])=>s+w*F(c,i,j),0);
  for(let k=0;k<data.columns.length;k+=Math.max(1,Math.floor(data.columns.length/45)))addColumn(data.columns[k]);
  for(let i=0;i<size;i++){
    const sharp=H[i].every(h=>Math.abs(h.e-1)<1e-8);
    if(!sharp||size===1)addRow([[i,i,1]]);
    if(sharp)for(let j=0;j<size;j++)if(j!==i)addRow([[Math.max(i,j),Math.min(i,j),1]]);
  }
  function check(active,scale){
    const choices=active.map(([k,w])=>[columns[k],w]),weights=integerWeights(choices,gap,size,scale);
    const used=choices.map(([c],k)=>[c,weights[k]]).filter(([,w])=>w>0n);
    const matrix=vertices.map((v,i)=>vertices.map((_,j)=>used.reduce((s,[c,w])=>s+w*gap(c,i,j),0n)));
    const negative=separate(matrix,masses);
    if(negative==='unknown')return {};
    if(!negative)return {proof:{n:size,method:'principal-copositivity',terms:used.map(([c,w])=>({
      kind:'physical',weight:String(w),endpoint:c.map((v,i)=>H[i][v].code)
    }))}};
    const base=negative.map((v,i)=>v*BigInt(masses[i]));
    const digits=Math.max(...base.map(x=>String(x).length)),trim=digits>80?10n**BigInt(digits-70):1n;
    const y=base.map(x=>Number(x/trim)),s=y.reduce((a,b)=>a+b,0),cut=[];
    for(let i=0;i<size;i++)for(let j=0;j<=i;j++)if(y[i]&&y[j])cut.push([i,j,(i===j?1:2)*y[i]*y[j]/(s*s)]);
    return {cut};
  }
  let stats;
  for(let it=0;it<(options.iters??90);it++){
    const matrix=rows.map(r=>columns.map(c=>value(c,r)));
    const sol=LP(matrix,rows.map(()=>1),columns.map(()=>1));
    if(sol.s!==0)throw Error('selector-pricing LP failed');
    const lo=1/sol.val,active=sol.x.map((x,i)=>[i,x/sol.val]).filter(([,w])=>w>1e-9);
    stats={it,lo,r:rows.length,c:columns.length};
    if(lo<=1+1e-7){
      let inserted=false;
      for(const scale of [1000,1e6,1e9]){
        const v=check(active,scale);
        if(v.proof)return {proof:v.proof,stats};
        if(v.cut&&addRow(v.cut)){inserted=true;break;}
      }
      if(inserted)continue;
    }
    const dual=new Map();
    for(let r=0;r<rows.length;r++)if(sol.dual[r]>1e-9)for(const [i,j,w]of rows[r]){
      const key=i*size+j;
      dual.set(key,(dual.get(key)||0)+w*sol.dual[r]/sol.val);
    }
    const pairs=[...dual].map(([key])=>[Math.floor(key/size),key%size]),ds=[...dual.values()];
    if(!pairs.length)break;
    const score=c=>pairs.reduce((s,[i,j],k)=>s+ds[k]*F(c,i,j),0);
    const candidates=[];
    for(const c of data.columns)if(!columnKeys.has(c.join(',')))candidates.push([score(c),c]);
    for(let k=0;k<12;k++){
      const c=columns[active[k%active.length][0]].slice();
      if(k>3)for(let i=0;i<size;i++)if(R()<.2)c[i]=R()*H[i].length|0;
      const v=fieldPrice(H,pairs,ds,c,dot,R);
      if(!columnKeys.has(v.c.join(',')))candidates.push([v.score,v.c]);
    }
    candidates.sort((a,b)=>a[0]-b[0]);
    let added=0;
    for(const [weight,c]of candidates){
      if(weight>=lo-1e-8)break;
      if(addColumn(c)&&++added>=7)break;
    }
    if(!added)break;
  }
  return {pending:true,stats};
}

if(process.argv[1]===fileURLToPath(import.meta.url)) {
  const [inputPath,outputPath,optionText='{}']=process.argv.slice(2);
  if(!inputPath||!outputPath)throw Error('usage: node price-principal-region.mjs input.json output.json [options-json]');
  const input=JSON.parse(readFileSync(inputPath,'utf8'));
  const result=pricePrincipalRegion(input.adjacency,input.sites,input.vertices,JSON.parse(optionText));
  writeFileSync(outputPath,JSON.stringify(result)+'\n');
  console.log(JSON.stringify({verified_lottery:Boolean(result.proof),...result.stats}));
}

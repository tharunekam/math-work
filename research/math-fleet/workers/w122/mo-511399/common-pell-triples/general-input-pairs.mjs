import {readFileSync} from 'node:fs';
import {isDeepStrictEqual} from 'node:util';
import {pathToFileURL} from 'node:url';
import {integerSquareRoot,runPrimitiveSearch} from './verify.mjs';

export function generalCommonPell(Bnum,coefficientCount,maximumInput){
  if(!Number.isSafeInteger(Bnum)||Bnum<3||!Number.isSafeInteger(coefficientCount)||coefficientCount<3)throw Error('Invalid general common Pell parameter');
  const B=BigInt(Bnum),multiplier=B*B-2n,coefficients=[];
  let previous=0n,current=1n;
  for(let i=0;i<coefficientCount;i++){
    coefficients.push(current);
    [previous,current]=[current,multiplier*current-previous+1n];
  }
  const fixed=[B*(B-2n),B*(B+2n)];
  const primitive=runPrimitiveSearch(coefficients,maximumInput,fixed);
  return {B:Bnum,coefficientCount,maximumInput,maximumCoefficientDigits:coefficients.at(-1).toString().length,
    fixed:fixed.map(String),...primitive};
}

export function completeCommonSquarePool(uNumber,vNumber,count){
  const u=BigInt(uNumber),v=BigInt(vNumber),D=u*v,rootD=integerSquareRoot(D),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a};
  if(!Number.isSafeInteger(uNumber)||!Number.isSafeInteger(vNumber)||!Number.isSafeInteger(count)||u<1n||v<=u||count<3)throw Error('Invalid full common-square parameters');
  if(rootD*rootD===D){
    const g=gcd(u,v),s=integerSquareRoot(u/g),t=integerSquareRoot(v/g),difference=t*t-s*s;
    if(s*s*g!==u||t*t*g!==v)throw Error('Invalid square-part factorization');
    const values=new Set;
    for(let x=1n;x*x<=difference;x++){
      if(difference%x)continue;
      const y=difference/x;
      if((y+x)%(2n*t)||(y-x)%(2n*s))continue;
      const P=(y+x)/(2n*t),Q=(y-x)/(2n*s),a=(P*P-1n)/u;
      if(a>0n&&P*P===1n+u*a&&Q*Q===1n+v*a)values.add(a);
    }
    const coefficients=[...values].sort((a,b)=>a<b?-1:1);
    return {status:'split',coefficients,totalFinite:coefficients.length};
  }
  let m=0n,d=1n,a=rootD,h0=0n,h1=1n,k0=1n,k1=0n,A,L;
  for(;;){
    const h=a*h1+h0,k=a*k1+k0;
    if(h*h-D*k*k===1n){A=h;L=k;break}
    [h0,h1]=[h1,h];[k0,k1]=[k1,k];m=d*a-m;d=(D-m*m)/d;a=(rootD+m)/d;
  }
  const limit=integerSquareRoot((A+1n)*(v-u)/(2n*v)),values=new Set,seeds=[];
  for(let P=1n;P<=limit;P++){
    if((P*P-1n)%u)continue;
    const b=(P*P-1n)/u,Q=integerSquareRoot(v*b+1n);
    if(Q*Q!==v*b+1n)continue;
    seeds.push(String(b));
    for(const sign of [-1n,1n]){
      let X=P,Y=Q;
      for(let exp=0;exp<=count+1;exp++){
        const coefficient=(X*X-1n)/u;
        if(1n+u*coefficient!==X*X||1n+v*coefficient!==Y*Y)throw Error('Invalid generated square pair');
        if(coefficient>0n)values.add(coefficient);
        [X,Y]=[A*X+sign*u*L*Y,sign*v*L*X+A*Y];
      }
    }
  }
  const coefficients=[...values].sort((a,b)=>a<b?-1:a>b?1:0).slice(0,count);
  if(coefficients.length!==count)throw Error('Missing complete reduced seed');
  return {status:'nonsplit',unit:[String(A),String(L)],seedBound:String(limit),seeds,coefficients};
}
function summarizeSearch(result) {
  return {triples:result.normalized_triple_count,noncontrol:result.tested_noncontrol_triples,
    controls:result.known_positive_product_checks,survivors:result.exact_candidate_count,
    extras:result.additional_positive_inputs.map(row=>({abc:row.coefficients,x:row.input,
      y:row.floor_square_root,gcd:row.divisor,sourceIndices:row.source_indices}))};
}

function descendingGcd(a,b) {while(b)[a,b]=[b,a%b];return a;}
function unionMarkedTriples(records) {
  const marks=new Map();
  let sourceTriples=0;
  for(const {coefficients,u,v,extras} of records) {
    for(let i=0;i<coefficients.length;i++)for(let j=i+1;j<coefficients.length;j++){
      const a=coefficients[i],b=coefficients[j],h=descendingGcd(a,b);
      for(let k=j+1;k<coefficients.length;k++) {
        const c=coefficients[k],g=descendingGcd(h,c),key=[a/g,b/g,c/g].join(',');
        sourceTriples++;
        if(!marks.has(key))marks.set(key,new Set());
        const known=marks.get(key);
        known.add(String(u*g));known.add(String(v*g));
      }
    }
    for(const item of extras)marks.get(item.abc.join(',')).add(String(item.x));
  }
  const distribution={},high=[];
  for(const [key,set] of marks){
    distribution[set.size]=(distribution[set.size]??0)+1;
    if(set.size>=4)high.push({abc:key.split(','),marks:[...set].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)});
  }
  return {sourceTriples,distinctCurves:marks.size,distribution,high};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href) {
  const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
  const baseFile=read('common-base-checks.json'),pairFile=read('small-input-pair-checks.json');
  const mode=process.argv[2]??'all',records=[];
  if(!['base','pairs','all'].includes(mode))throw Error('Expected base, pairs or all');
  let directComparisons=0;
  if(mode!=='base')for(const expected of pairFile.rows){
    const pool=completeCommonSquarePool(expected.u,expected.v,pairFile.count);
    const cs=pool.coefficients.map(String),known=new Set(cs);
    const upper=cs.length&&pool.status!=='split'?Math.min(Number(cs.at(-1)),pairFile.directCoefficientCeiling):
      pairFile.directCoefficientCeiling;
    // A split pool is finite. Check every coefficient through the direct ceiling.
    for(let b=1;b<=upper;b++){
      const p=1+b*expected.u,q=1+b*expected.v;
      const direct=Number.isInteger(Math.sqrt(p))&&Number.isInteger(Math.sqrt(q));
      if(direct!==known.has(String(b)))throw Error('Direct prefix check failed');
      directComparisons++;
    }
    const [u,v]=[expected.u,expected.v].map(BigInt);
    const search=cs.length>=3?summarizeSearch(runPrimitiveSearch(pool.coefficients,pairFile.inputLimit,[u,v])):
      {triples:0,noncontrol:0,controls:0,survivors:0,extras:[]};
    const actual={u:expected.u,v:expected.v,status:pool.status,unit:pool.unit??null,seedBound:pool.seedBound??null,
      seeds:pool.seeds??null,coefficients:cs,...search};
    if(!isDeepStrictEqual(actual,expected))throw Error('Changed input pair '+[u,v]);
    records.push({coefficients:pool.coefficients,u,v,extras:search.extras});
  }
  if(mode!=='pairs')for(const expected of baseFile.rows){
    const q=generalCommonPell(expected.B,expected.count,expected.inputLimit);
    const actual={B:q.B,count:q.coefficientCount,inputLimit:q.maximumInput,digits:q.maximumCoefficientDigits,
      fixed:q.fixed,...summarizeSearch(q)};
    if(!isDeepStrictEqual(actual,expected))throw Error('Changed common base '+q.B);
    let p=0n,c=1n;const B=BigInt(q.B),coefficients=[];
    for(let j=0;j<q.coefficientCount;j++){coefficients.push(c);[p,c]=[c,(B*B-2n)*c-p+1n];}
    records.push({coefficients,u:BigInt(q.fixed[0]),v:BigInt(q.fixed[1]),extras:actual.extras});
  }
  if(mode!=='base' && directComparisons!==pairFile.directComparisons)throw Error('Direct comparison coverage');
  let union;
  if(mode==='all'){
    union=unionMarkedTriples(records);
    union.high.sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
    const expected=pairFile.union;
    expected.high.sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
    if(!isDeepStrictEqual(union,expected))throw Error('Changed union of generated triples');
  }
  console.log(JSON.stringify({mode,records:records.length,directComparisons,union}));
}

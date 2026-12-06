import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {integerSquareRoot,runPrimitiveSearch} from './verify.mjs';
import {extendModels} from './common-group-extension.mjs';
import {fac} from '../projective-grids/retained-mark-completions.mjs';

function integerGcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function squarefree(n){return fac(n).reduce((d,p)=>d%p===0n?d/p:d*p,1n);}
function limitedUnit(D) {
  const root=integerSquareRoot(D);if(root*root===D)return null;
  let m=0n,d=1n,a=root,h0=0n,h1=1n,k0=1n,k1=0n;
  for(;;){
    const h=a*h1+h0,k=a*k1+k0;
    if(h.toString(2).length>256)return null;
    if(h*h-D*k*k===1n)return [h,k];
    [h0,h1]=[h1,h];[k0,k1]=[k1,k];m=d*a-m;d=(D-m*m)/d;a=(root+m)/d;
  }
}
function splitSeeds(u,v,d,e) {
  const g=integerGcd(v*d,u*e),w=(v-u)/g;
  const s=integerSquareRoot(v*d/g),t=integerSquareRoot(u*e/g);
  if(g*w!==v-u||g*s*s!==v*d||g*t*t!==u*e)throw Error('Invalid split class');
  let divisors=[1n];
  for(const p of new Set(fac(w))){
    let n=w,power=1n;const more=[];
    while(n%p===0n){n/=p;power*=p;for(const h of divisors)more.push(h*power);}
    divisors=divisors.concat(more);
  }
  const seeds=[];
  for(const x of divisors){
    const y=w/x;
    if(x>y||(x+y)%(2n*s)||(y-x)%(2n*t))continue;
    const P=(x+y)/(2n*s),Q=(y-x)/(2n*t),b=(d*P*P-1n)/u;
    if(b>=0n&&1n+u*b===d*P*P&&1n+v*b===e*Q*Q)seeds.push(b);
  }
  return seeds;
}
function coefficientPool(a,u,v) {
  const d=squarefree(1n+u*a),e=squarefree(1n+v*a),D=u*v*d*e;
  const unit=limitedUnit(D),seen=new Set,values=new Set;
  function addSeed(b) {
    if(seen.has(b))return;
    const X=1n+u*b,Y=1n+v*b;if(X%d||Y%e)return;
    const p=integerSquareRoot(X/d),q=integerSquareRoot(Y/e);
    if(d*p*p!==X||e*q*q!==Y)return;
    seen.add(b);if(b>0n)values.add(b);if(!unit)return;
    const [A,L]=unit;
    for(const sign of [-1n,1n]){
      let P=p,Q=q;
      for(let j=1;j<=5;j++){
        [P,Q]=[A*P+sign*u*e*L*Q,sign*v*d*L*P+A*Q];
        const c=(d*P*P-1n)/u;
        if(1n+u*c!==d*P*P||1n+v*c!==e*Q*Q)throw Error('Invalid deformed coefficient');
        if(c>=10n**160n)break;
        if(c>0n)values.add(c);
      }
    }
  }
  addSeed(a);
  if(integerSquareRoot(D)**2n===D)for(const b of splitSeeds(u,v,d,e))addSeed(b);
  if(unit){
    const limit=integerSquareRoot((unit[0]+1n)*(v-u)/(2n*v*d));
    if(limit<=200000n)for(let P=1n;P<=limit;P++){
      const b=(d*P*P-1n)/u;if(b>=0n&&1n+u*b===d*P*P)addSeed(b);
    }
  }
  const bound=20000n,pmax=integerSquareRoot((1n+u*bound)/d),qmax=integerSquareRoot((1n+v*bound)/e);
  if(pmax<=bound||qmax<=bound){
    const [g,h,stop]=pmax<=qmax?[d,u,pmax]:[e,v,qmax];
    for(let z=1n;z<=stop;z++){
      const b=(g*z*z-1n)/h;if(1n+h*b===g*z*z)addSeed(b);
    }
  }else for(let b=0n;b<=bound;b++)addSeed(b);
  return [...values].sort((x,y)=>x<y?-1:x>y?1:0);
}
function searchDeformations(sources) {
  const models=new Map,rows=[];
  let triples=0,noncontrol=0,survivors=0;
  for(const model of sources)for(let i=0;i<model.marks.length;i++)for(let j=i+1;j<model.marks.length;j++){
    const u=BigInt(model.marks[i]),v=BigInt(model.marks[j]),pools=model.abc.map(a=>coefficientPool(BigInt(a),u,v));
    const coefficients=[...new Set(pools.flat())].sort((a,b)=>a<b?-1:a>b?1:0);
    const indices=new Map(coefficients.map((x,k)=>[x,k])),selection=new Set;
    for(const a of pools[0])for(const b of pools[1])for(const c of pools[2]){
      if(a===b||a===c||b===c)continue;
      const triple=[indices.get(a),indices.get(b),indices.get(c)].sort((x,y)=>x-y);
      const indexKey=triple.join(',');
      if(selection.has(indexKey))continue;
      selection.add(indexKey);
      const g=integerGcd(integerGcd(a,b),c),key=triple.map(k=>coefficients[k]/g).join(',');
      if(!models.has(key))models.set(key,new Set);
      models.get(key).add(String(u*g));models.get(key).add(String(v*g));
    }
    const result=runPrimitiveSearch(coefficients,20000,[u,v],[...selection].map(t=>t.split(',').map(Number)));
    for(const hit of result.additional_positive_inputs)models.get(hit.coefficients.join()).add(String(hit.input));
    triples+=result.normalized_triple_count;noncontrol+=result.tested_noncontrol_triples;survivors+=result.exact_candidate_count;
    rows.push({source:model.abc,u:String(u),v:String(v),poolSizes:pools.map(p=>p.length),triples:selection.size,
      noncontrol:result.tested_noncontrol_triples,survivors:result.exact_candidate_count,
      extras:result.additional_positive_inputs.map(h=>[h.coefficients,h.input,h.floor_square_root])});
  }
  return {models,rows,triples,noncontrol,survivors};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
  const read=n=>JSON.parse(readFileSync(new URL('../projective-grids/'+n,import.meta.url),'utf8'));
  const originals=read('models.json').concat(read('fourmarks-projective-three-src.json')).filter(m=>m.marks.length===5);
  const {models,rows,triples,noncontrol,survivors}=searchDeformations(originals),result=extendModels(models);
  delete result.promoted;
  if(rows.length!==110||triples!==150592||noncontrol!==3011554039||result.curves!==150489||
    result.regular!==631||result.halfAdded!==0||result.translatedCoordinates!==5516056||
    result.after[2]!==149817||result.after[3]!==657||result.after[4]!==4||result.after[5]!==11)
    throw Error('Deformation census changed');
  console.log(JSON.stringify({triples,noncontrol,survivors,result,rows}));
}

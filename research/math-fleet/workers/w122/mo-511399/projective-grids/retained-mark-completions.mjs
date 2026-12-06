import {pathToFileURL} from 'node:url';
import {readFileSync} from 'node:fs';
import {solve,checkAll} from './complete-three-fibers.mjs';
import {firstSieve} from './single-orbit-exponent-sieve.mjs';
const Z=BigInt,abs=v=>v<0n?-v:v;function gc(a,b){while(b)[a,b]=[b,a%b];return abs(a)}function pw(a,b,p){let r=1n;for(;b;b>>=1n,a=a*a%p)if(b&1n)r=r*a%p;return r}
const pc=new Map([[2n,true],[3n,true]]),fs=new Map([[1n,[]],[2n,[2n]],[3n,[3n]]]);function pp(n){if(pc.has(n))return pc.get(n);if(n<2n||n%2n===0n)return false;let f=n-1n,k=0;while(!(f&1n)){f>>=1n;k++}for(let a of [2n,3n,5n,7n,11n,13n,17n]){if(a>=n)break;let z=pw(a,f,n);if(z===1n||z===n-1n)continue;let ok=false;for(let h=1;h<k;h++){z=z*z%n;if(z===n-1n){ok=true;break}}if(!ok){pc.set(n,false);return false}}let divs=new Set(fac(n-1n));for(let q of divs){let good=false;for(let a=2n;a<Math.min(2000,Number(n));a++)if(pw(a,n-1n,n)===1n&&gc(pw(a,(n-1n)/q,n)-1n,n)===1n){good=true;break}if(!good)throw Error('Primality witness for '+n)}pc.set(n,true);return true}
function fac(n){if(fs.has(n))return fs.get(n);let point=0n;for(let a of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%a===0n){point=a;break}if(point===n){fs.set(n,[n]);return[n]}if(!point&&pp(n)){fs.set(n,[n]);return[n]}if(!point){for(let c=1n;point<=1n||point===n;c++){let x=2n,y=2n;point=1n;for(let i=0;point===1n&&i<100000;i++){x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;point=gc(x-y,n)}}}let ff=[...fac(point),...fac(n/point)].sort((a,b)=>a<b?-1:1);fs.set(n,ff);return ff}
function sf(n){let ans=1n;for(let p of fac(n)){if(ans%p===0n)ans/=p;else ans*=p}return ans}function sfp(a,b){return a*b/gc(a,b)**2n}function perShort(n,cap){if(n===1n)return 0;let s=Z(Math.floor(Math.sqrt(Number(n))));while((s+1n)**2n<=n)s++;while(s*s>n)s--;let p=0n,q=1n,a=s;for(let i=1;i<=cap;i++){p=q*a-p;q=(n-p*p)/q;if(q===1n)return i;a=(s+p)/q}return cap+1}
function transSpecifications(models,cap){let periods=new Map,records=[];const per=n=>{if(!periods.has(n))periods.set(n,perShort(n,cap));return periods.get(n)};
for(let mo of models){for(let pos=0;pos<3;pos++){let c=mo.abc[pos],ab=mo.abc.filter((v,i)=>i!==pos),xs=mo.marks,ds=xs.map(x=>sf(1n+Z(c)*Z(x))),ks=xs.map(x=>sf(Z(x)));for(let i=0;i<xs.length;i++)for(let j=i+1;j<xs.length;j++)for(let k=j+1;k<xs.length;k++){let I=[i,j,k],fields=[[i,j],[i,k],[j,k]].map(([i,j])=>sfp(sfp(ks[i],ks[j]),sfp(ds[i],ds[j]))),P=fields.map(per);records.push({ab,c,X:I.map(i=>xs[i]),ds:I.map(i=>String(ds[i])),D:fields.map(String),per:P})}}}return records}
function run(config,cap){let q=[],extra=[];for(let row of config){let {ab,c,X,ds,per}=row;const split=per.includes(0);if(!split&&per.filter(n=>n<=cap).length<2){q.push({status:'large periods'});continue}let cen=split?0:[2,1,0][per.indexOf(Math.max(...per))],ids=[cen,...[0,1,2].filter(i=>i!==cen)],A=ids.map(i=>X[i]),C=ids.map(i=>ds[i]);try{let z=solve(A,C,true),r=checkAll(A,[z],[C]);if(!z.sol.includes(String(c)))throw Error('missing source coefficient');q.push({status:'closed',pairs:r.pairs,K:r.max_index,sol:z.sol});let other=z.sol.filter(s=>!ab.map(String).includes(s)&&s!==String(c));if(other.length)extra.push({ab,c,X,other});}catch(e){q.push({status:String(e)})}}return{rows:q,extra}}
function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let u=(x+n/x)>>1n;if(u>=x)return x;x=u}}
function rigid(models,configs,rows){
  const checked=[],repeated=[];
  for(const model of models)for(const c of model.abc){
    const ab=model.abc.filter(x=>x!==c);
    const available=configs.map((r,i)=>[r,i]).filter(([r])=>r.c===c&&String(r.ab)===String(ab));
    const omitted=model.marks.length===4?[-1]:model.marks.map((_,i)=>i);
    for(const omit of omitted){
      const four=model.marks.filter((x,i)=>i!==omit);
      const choices=available.filter(([r,i])=>r.X.every(x=>four.includes(x))&&rows[i].status==='closed').sort((u,v)=>(rows[u[1]].pairs??Infinity)-(rows[v[1]].pairs??Infinity));
      if(!choices.length)throw Error('A retained four-mark set lacks a complete projection');
      const [projection,i]=choices[0];
      const valid=rows[i].sol.filter(k=>four.every(x=>{const y=[...ab,k].reduce((p,t)=>p*(1n+Z(t)*Z(x)),1n);return root(y)**2n===y}));
      if(!valid.includes(String(c)))throw Error('Source model missing');
      for(const v of valid)if(v!==String(c)){
        if(!ab.map(String).includes(v))throw Error('Another distinct coefficient: '+JSON.stringify([model.abc,four,v]));
        repeated.push({original:model.abc,c,four,v});
      }
      checked.push({original:model.abc,c,four,projection:projection.X,valid});
    }
  }
  return {checked,repeated};
}
export {fac};

if (process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href) {
  const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
  const models=read('models.json').concat(read('fourmarks-projective-three-src.json'));
  if(models.length!==95)throw Error('Unexpected source count');
  for(const model of models){
    if(model.abc.length!==3||new Set(model.abc).size!==3||model.abc.some(a=>!Number.isSafeInteger(a)||a<=0))throw Error('Invalid source coefficients');
    for(const x of model.marks){
      const y=model.abc.reduce((z,a)=>z*(1n+Z(a)*Z(x)),1n);
      if(!Number.isSafeInteger(x)||x<=0||root(y)**2n!==y)throw Error('Invalid source input');
    }
  }
  const configs=transSpecifications(models,3000);
  const result=run(configs,3000);
  const paired=result.rows.filter(r=>r.status==='closed');
  const pairs=paired.reduce((n,r)=>n+r.pairs,0);
  let singleCount=0, oneFieldOrbits=0, modularTests=0, highestStage=0;
  for(const [i,record] of result.rows.entries()){
    if(record.status==='closed')continue;
    if(record.status!=='large periods')throw Error(record.status);
    const config=configs[i];
    const checked=firstSieve(config);
    if(checked.status!=='closed'||!checked.solutions.includes(String(config.c)))throw Error('Incomplete single-field replay');
    if(checked.solutions.some(s=>s!==String(config.c)))throw Error('Unexpected extra coefficient in the single-field projections');
    result.rows[i]={status:'closed',method:'single-orbit sieve',sol:checked.solutions,
      orbits:checked.orbits,work:checked.work,stage:checked.at,exponent_bound:checked.bound,
      final_modulus:checked.L,indices:checked.indices};
    singleCount++;
    oneFieldOrbits+=checked.orbits;
    modularTests+=checked.work;
    highestStage=Math.max(highestStage,checked.at);
  }
  const summary=rigid(models,configs,result.rows);
  if(configs.length!==1338||paired.length!==1237||pairs!==88900||singleCount!==101||
      oneFieldOrbits!==1871||modularTests!==4826124||highestStage!==439||
      summary.checked.length!==417||summary.repeated.length!==8||result.extra.length!==7)throw Error('Receipt changed');
  const out={sources:models.length,prescribed_triples:configs.length,complete_triples:result.rows.length,
    paired_projections:paired.length,orbit_pairs:pairs,single_field_projections:singleCount,
    single_field_orbits:oneFieldOrbits,modular_tests:modularTests,largest_stage:highestStage,
    retained_four_cases:summary.checked.length,repeated_coefficient_cases:summary.repeated,
    proper_three_mark_replacements:result.extra};
  if(process.argv.includes('--rows'))Object.assign(out,{configs,rows:result.rows,four:summary.checked});
  console.log(JSON.stringify(out));
}

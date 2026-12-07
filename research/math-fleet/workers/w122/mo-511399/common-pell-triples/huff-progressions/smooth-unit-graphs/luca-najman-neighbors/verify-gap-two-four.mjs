import assert from 'node:assert/strict';
import fs from 'node:fs';
import {boundedCoefficientSearch,certifyInputFactors,completeRoots,heightFactors} from './verify-consecutive-97.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function gapPell(lowKernels,highKernel,primeList,den) {
 const maxTrace=den===2?473599589105798n:407479035814853n,limit=den===2?maxTrace:(maxTrace**3n-3n*maxTrace)/2n;
 const primes=primeList.map(BigInt),numerators=[],counts={fields:0,convergents:0,units:0,powers:0,solutions:0};
 function root(d){let s=BigInt(Math.floor(Math.sqrt(Number(d))));while(s*s>d)s--;while((s+1n)**2n<=d)s++;return s;}
 function smooth(n){for(const p of primes)while(n%p===0n)n/=p;return n===1n;}
 for(const l of lowKernels) {
  const d=l*highKernel;if(den===2?d%4n!==3n:d%8n!==5n)continue;
  counts.fields++;const s=root(d);let m=0n,v=1n,a=s,pp=0n,p=1n,qq=1n,q=0n,step=0;
  for(;;){[pp,p]=[p,a*p+pp];[qq,q]=[q,a*q+qq];step++;if(p>limit)break;m=v*a-m;v=(d-m*m)/v;if(v===1n&&step%2===0)break;a=(s+m)/v;}
  counts.convergents+=step;if(p>limit)continue;if(p*p-d*q*q!==1n)throw Error('fundamental norm');
  counts.units++;let X=p,Y=q;while(X<=limit){counts.powers++;let trace;
   if(den===2){if(X%2n===0n)trace=X;}
   else{let t=BigInt(Math.floor(Math.cbrt(Number(2n*X))));while((t+1n)**3n-3n*(t+1n)<=2n*X)t++;while(t**3n-3n*t>2n*X)t--;if(t>=3n&&t%2n===1n&&t**3n-3n*t===2n*X)trace=t;}
   if(trace!==undefined){const half=BigInt(den)/2n,left=trace-half,right=trace+half;if(smooth(left)&&smooth(right)){numerators.push(String(left));counts.solutions++;}}
   [X,Y]=[p*X+d*q*Y,p*Y+q*X];
  }
 }
 return {numerators,counts};
}

function buildGapPools(entries,primes) {
 const groups=new Map();
 for(const row of entries){const [q,p]=row;if(!groups.has(+q))groups.set(+q,[]);groups.get(+q).push(BigInt(p));}
 const P=primes.map(BigInt),result=[];
 function rt(n){if(n<2n)return n;let v=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const u=(v+n/v)/2n;if(u>=v)return v;v=u;}}
 for(const gap of [2,4]) {
  const delta=BigInt(gap),pools=new Map();let divisors=0,heights=0,tests=0;
  for(const [q,values] of groups){if(gap%q)continue;for(const p of values){
    const M=p*(delta/BigInt(q)),ds=[1n];let rem=M;
    for(const f of P){const old=ds.length;let pow=1n;while(rem%f===0n){rem/=f;pow*=f;for(let i=0;i<old;i++)ds.push(ds[i]*pow);}}
    if(rem!==1n)throw Error('unexpected source factor');
    for(const a of ds){divisors++;const b=a+delta;if((M+delta)%b)continue;
      const bx=M/a-1n;if(bx<=0n||bx%b)continue;
      const h=bx/b,U=1n+a*h,V=1n+b*h;if(a*V!==M||b*U!==M+delta)throw Error('ratio identity');
      let n=U*V,d=1n;for(const f of P){let odd=false;while(n%f===0n){odd=!odd;n/=f;}if(odd)d*=f;}if(n!==1n)throw Error('unexpected raw support');
      if(!pools.has(a))pools.set(a,new Map());if(pools.get(a).has(h))throw Error('duplicate height');
      pools.get(a).set(h,d);heights++;
    }
   }}
  const models=[];
  for(const [a,group] of pools){const b=a+delta,rows=[...group].sort(([j],[k])=>j<k?-1:1);
   for(const [h] of rows){const c=a+b+a*b*h,xs=[];for(const [x,d] of rows){tests++;const n=1n+c*x;if(n%d===0n && rt(n/d)**2n===n/d)xs.push(String(x));}
    if(xs.length>=4)models.push({abc:[String(a),String(b),String(c)],xs});}}
  models.sort((a,b)=>{const x=a.abc.map(BigInt),y=b.abc.map(BigInt);for(let j=0;j<3;j++)if(x[j]!==y[j])return x[j]<y[j]?-1:1;return 0;});
  const data=[...pools].map(([a,map])=>({a:String(a),b:String(a+delta),rows:[...map].sort(([x],[y])=>x<y?-1:1).map(([h,d])=>[String(h),String(d)])})).sort((x,y)=>BigInt(x.a)<BigInt(y.a)?-1:1);
  result.push({gap,divisors,pairs:pools.size,heights,tests,models,data});
 }
 return result;
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
const read=name=>fs.readFileSync(new URL(name,import.meta.url),'utf8');
const proof=JSON.parse(read('./gap-two-four-certificate.json'));
const tables=[1,2,4].map(d=>[d,read(d===1?'./consecutive-neighbors-97.txt':'./primitive-numerators-'+d+'.txt').trim().split(/\s+/)]);
function source(){
    const powerset=values=>values.reduce((list,p)=>list.concat(list.map(d=>d*BigInt(p))),[1n]);
    const low=powerset(primes.slice(0,15)),high=powerset(primes.slice(15));
    for(const [index,den] of [2,4].entries()){
        const counts={},numbers=[];
        for(const h of high){
            const r=gapPell(low,h,primes,den);
            numbers.push(...r.numerators);
            for(const [k,n] of Object.entries(r.counts))counts[k]=(counts[k]||0)+n;
        }
        numbers.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
        assert.deepEqual(numbers,tables.find(([d])=>d===den)[1]);
        assert.deepEqual(counts,proof.source[index]);
    }
}
function project(){
    const entries=tables.flatMap(([d,rows])=>rows.map(p=>[d,p]));
    const pools=buildGapPools(entries,primes),all=[];
    for(const [i,row] of pools.entries()){
        const {data,...summary}=row;
        const bounded=boundedCoefficientSearch(data,10n**12n,4,completeRoots);
        assert.deepEqual({...summary,bounded},proof.groups[i]);
        all.push(...data.map(r=>[r.a,r.rows]));
    }
    assert.deepEqual(certifyInputFactors(all,heightFactors,4),proof.audit);
    const models=pools.flatMap(p=>p.models);
    assert.equal(models.length,proof.full.length);
    const gcd=(a,b)=>b?gcd(b,a%b):a;
    for(const [i,model] of models.entries()){
        const abc=model.abc.map(Number),g=abc.reduce(gcd);
        const normalized=genericCover(abc.map(a=>a/g));
        const marks=normalized.marks.filter(([x])=>BigInt(x)%BigInt(g)===0n).map(([x,y])=>[String(BigInt(x)/BigInt(g)),y]);
        assert.deepEqual({abc,normalized,marks},proof.full[i]);
    }
    console.log(JSON.stringify(proof.full.map(r=>({abc:r.abc,marks:r.marks}))));
}
const mode=process.argv[2]??'--all';
if(mode==='--all'||mode==='--source')source();
if(mode==='--all'||mode==='--projection')project();
if(!['--all','--source','--projection'].includes(mode))throw Error('use --all, --source, or --projection');

import assert from 'node:assert/strict';
import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import * as verification from './supported-height-utilities.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {factor as factorHeight} from '../../../../projective-grids/complete-three-fibers.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function projectFour(anchor, previous, appendix, fields, common){
 const {equal,requireTrue,gcd,exact,enumerateSupported,splitSolutions,field,heightKernel}=common;
 equal(appendix.source, previous.source, 'identity of previous finite support table');
 equal(anchor.source, previous.source, 'identity of original finite support table');
 const heights=anchor.heights.map(([h,d])=>[h,Number(d)]),modCache=new Map();
 const primes=anchor.primes.map(BigInt);
 requireTrue(heights.length===757,'number of supported heights');
 for(const [h,d] of heights) {
   let n=(1n+BigInt(h))*(1n+2n*BigInt(h)),kernel=1n;
   for(const p of primes){let parity=false;while(n%p===0n){n/=p;parity=!parity;}if(parity)kernel*=p;}
   requireTrue(n===1n && kernel===BigInt(d),'supported height and multiplier');
 }
 function impossible(rows,m) {
   requireTrue(m>=2 && m<=5000,'local modulus');
   let squares=modCache.get(m);
   if(!squares){squares=new Set();for(let y=0;y<m;y++)squares.add(y*y%m);modCache.set(m,squares);}
   const allowed=rows.map(([h,d])=>{const s=new Set();for(const r of squares)s.add((d%m)*r%m);return s;});
   for(let c=0;c<m;c++)if(rows.every(([h],i)=>allowed[i].has((1+(h%m)*c)%m)))return false;
   return true;
 }
 const frequencies={},models=new Map();
 const counts=enumerateSupported(heights,anchor.sieve.moduli,4,(ids,ordinal)=>{
   const original=ids.map(i=>heights[i]),g=original.map(r=>r[0]).reduce(gcd),t=original.map(([h,d])=>[h/g,d]),code=appendix.assignment[ordinal];
   requireTrue(Number.isInteger(code)&&code!==0,'complete four-height assignment');
   let candidates=[];
   if(code>0){
     const item=fields[code-1];
     requireTrue(!!item&&item.triple.length===3&&new Set(item.triple.map(r=>r[0])).size===3,'three distinct anchors');
     for(const [h,d] of item.triple)requireTrue(t.some(([a,b])=>a===h&&b===d),'selected field covers the row');
     candidates=item.answer.solutions;
   } else if(code<=-10000){
     const entry=appendix.split[-code-10000];
     requireTrue(entry.i===ordinal && entry.pair.length===2&&entry.pair[0]!==entry.pair[1],'split system');
     const [a,b]=entry.pair.map(i=>t[i]);
     requireTrue(field(heightKernel(a[0]),BigInt(a[1]))===field(heightKernel(b[0]),BigInt(b[1])),'split square classes');
     const result=splitSolutions(t,entry.pair);
     equal(result,{divisors:entry.divisors,solutions:entry.solutions},'split divisor replay');
     candidates=result.solutions;
   } else {
     requireTrue(impossible(original,-code),'local obstruction');
   }
   const cs=candidates.map(BigInt).filter(c=>c>0n&&c%BigInt(g)===0n&&exact(t,c)).map(c=>c/BigInt(g)).sort((a,b)=>a<b?-1:a>b?1:0);
   const key=cs.join(',');frequencies[key]=(frequencies[key]||0)+1;
   for(const c of cs){if(c<=2n)continue;const k=String(c);if(!models.has(k))models.set(k,new Set());for(const [h] of original)models.get(k).add(h);}
 });
 requireTrue(appendix.assignment.length===counts.frontier,'coverage length');
 const positive=Object.fromEntries([...models].map(([c,h])=>[c,[...h].sort((a,b)=>a-b)]));
 return {counts,frequencies,positive};
}

function read(name) {
    return JSON.parse(fs.readFileSync(new URL(name, import.meta.url),'utf8'));
}
const anchor=read('./fifteen-prime-anchor-certificate.json');
const previous=read('./unanchored-five-and-six.json');
const appendix=read('./unanchored-four.json');
const fields=previous.fields.concat(...appendix.parts.map(read));
const mode=process.argv[2]??'--all';
function projection() {
    const p=projectFour(anchor,previous,appendix,fields,verification);
    assert.deepStrictEqual(p,appendix.projection);
    for(const expected of appendix.wholeFibers) {
        assert.deepStrictEqual(genericCover(expected.abc),expected);
    }
    const covered=previous.anchorWholeFibers.concat(appendix.wholeFibers);
    for(const [c,marks] of Object.entries(p.positive)) {
        const q=covered.find(row=>row.abc.join(',')==='1,2,'+c);
        assert(q);
        assert.deepStrictEqual(q.marks.map(([x])=>Number(x)),marks);
    }
    console.log(JSON.stringify({counts:p.counts,frequencies:p.frequencies,models:p.positive,additionalFields:fields.length-previous.fields.length}));
}
if(mode==='--projection') {
    projection();
} else if(mode==='--fields') {
    const first=Number(process.argv[3]),last=Number(process.argv[4]);
    assert(Number.isInteger(first)&&Number.isInteger(last)&&first>=0&&first<=last&&last<=fields.length);
    for(let i=first;i<last;i++)verification.verifyFixedField(fields[i],firstSieve,balancedOrbits,factorHeight);
} else if(mode==='--all') {
    for(let i=0;i<fields.length;i+=25) {
        const last=Math.min(i+25,fields.length);
        const run=spawnSync(process.execPath,['--max-old-space-size=256',fileURLToPath(import.meta.url),'--fields',String(i),String(last)],{stdio:'inherit'});
        if(run.error)throw run.error;
        assert.equal(run.status,0);
    }
    projection();
} else {
    throw Error('use --all, --projection, or --fields FIRST LAST');
}

import fs from 'node:fs';
import {spawnSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {factor as factorHeight} from '../../../../projective-grids/complete-three-fibers.mjs';
import {genericCover} from '../../../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

import {requireTrue, equal, gcd, exact, enumerateSupported, splitSolutions, field, heightKernel, verifyFixedField} from './supported-height-utilities.mjs';

function verifyFixedProjection(anchor, certificate, size) {
    const group=certificate.groups[size===6?'six':'five'];
    const expectedPrimes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47];
    equal(anchor.primes,expectedPrimes,'author primes');
    const heights=anchor.heights.map(([h,d])=>[h,Number(d)]);
    requireTrue(heights.length===757&&heights.every(([h,d],i)=>Number.isSafeInteger(h)&&Number.isSafeInteger(d)&&h>0&&d>0&&(i===0||heights[i-1][0]<h)),'height order and bounds');
    for(const [h,d] of heights) {
        let v=(1n+BigInt(h))*(1n+2n*BigInt(h)),kernel=1n;
        for(const p of expectedPrimes.map(BigInt)) {
            let odd=false;
            while(v%p===0n) { v/=p;odd=!odd; }
            if(odd)kernel*=p;
        }
        requireTrue(v===1n&&kernel===BigInt(d),'height support and square class');
    }
    const frequencies={},positive=new Map();
    const counts=enumerateSupported(heights,anchor.sieve.moduli,size,(ids,ordinal)=>{
        const g=ids.map(i=>heights[i][0]).reduce(gcd);
        const t=ids.map(i=>[heights[i][0]/g,heights[i][1]]);
        const code=group.assignment[ordinal];requireTrue(Number.isInteger(code),'cover entry');
        let candidates;
        if(code>=0) {
            const item=certificate.fields[code];
            requireTrue(item.triple.length===3 && new Set(item.triple.map(r=>r[0])).size===3,'distinct field anchors');
            for(const [h,d] of item.triple)requireTrue(t.some(([a,b])=>a===h&&b===d),'field containment');
            candidates=item.answer.solutions;
        } else {
            const s=group.split[-code-1];
            requireTrue(s.row===ordinal&&s.pair.length===2&&s.pair[0]!==s.pair[1],'split index');
            const [a,b]=s.pair.map(i=>t[i]);
            requireTrue(field(heightKernel(a[0]), BigInt(a[1]))===field(heightKernel(b[0]),BigInt(b[1])),'split radicand');
            const actual=splitSolutions(t,s.pair);
            equal(actual,{divisors:s.divisors,solutions:s.solutions},'split factor enumeration');
            candidates=actual.solutions;
        }
        const coefficients=candidates.map(BigInt).filter(c=>c>0n&&c%BigInt(g)===0n&&exact(t,c)).map(c=>c/BigInt(g));
        coefficients.sort((a,b)=>a<b?-1:a>b?1:0);
        const label=coefficients.join(',');
        frequencies[label]=(frequencies[label]||0)+1;
        for(const c of coefficients.filter(c=>c>2n)) {
            const key=String(c);
            if(!positive.has(key))positive.set(key,new Set());
            for(const i of ids)positive.get(key).add(heights[i][0]);
        }
    });
    equal(counts,group.counts,'complete modular frontier');
    requireTrue(group.assignment.length===counts.frontier,'complete assignment');
    const models=Object.fromEntries([...positive].map(([c,rows])=>[c,[...rows].sort((a,b)=>a-b)]));
    const projection={decided:counts.frontier,frequencies,positive:models};
    requireTrue(projection.decided===group.projection.decided,'decided count');
    const freq=x=>Object.entries(x).sort((a,b)=>a[0].localeCompare(b[0]));
    equal(freq(frequencies),freq(group.projection.frequencies),'coefficient frequencies');
    equal(models,group.projection.positive,'positive models');
    return {size,counts,projection};
}
const localPath=name=>fileURLToPath(new URL(name,import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(localPath(name),'utf8'));
const anchor=read('./fifteen-prime-anchor-certificate.json');
const certificate=read('./unanchored-five-and-six.json');
equal(certificate.source,anchor.source,'source identity');
function project() {
    const results=[6,5].map(size=>verifyFixedProjection(anchor,certificate,size));
    for(const expected of certificate.anchorWholeFibers) {
        equal(genericCover(expected.abc),expected,'unrestricted original fiber '+expected.abc.join(','));
    }
    console.log(JSON.stringify({results,ordinaryModels:certificate.anchorWholeFibers.map(r=>({abc:r.abc,marks:r.marks}))}));
}
const mode=process.argv[2]??'--all';
if(mode==='--projection') {
    project();
} else if(mode==='--fields') {
    const from=Number(process.argv[3]),to=Number(process.argv[4]);
    requireTrue(Number.isInteger(from)&&Number.isInteger(to)&&from>=0&&to>=from&&to<=certificate.fields.length,'field interval');
    for(let i=from;i<to;i++) verifyFixedField(certificate.fields[i],firstSieve,balancedOrbits,factorHeight);
} else if(mode==='--all') {
    for(let from=0;from<certificate.fields.length;from+=25) {
        const to=Math.min(from+25,certificate.fields.length);
        const command=spawnSync(process.execPath,['--max-old-space-size=192',fileURLToPath(import.meta.url),'--fields',String(from),String(to)],{stdio:'inherit'});
        if(command.error)throw command.error;
        requireTrue(command.status===0,'field range '+from+' to '+to);
    }
    project();
} else throw Error('use --all, --projection, or --fields FIRST LAST');

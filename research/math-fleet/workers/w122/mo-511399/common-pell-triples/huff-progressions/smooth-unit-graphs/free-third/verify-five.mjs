import assert from 'node:assert/strict';
import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {gunzipSync} from 'node:zlib';
import {fileURLToPath} from 'node:url';
import {spawnSync} from 'node:child_process';
import {firstSieve} from '../../../../projective-grids/single-orbit-exponent-sieve.mjs';
import {balancedOrbits} from '../../../../projective-grids/balanced-pell-orbits.mjs';
import {factor} from '../../../../projective-grids/complete-three-fibers.mjs';

const here=name=>fileURLToPath(new URL(name,import.meta.url));
const read=name=>JSON.parse(fs.readFileSync(here(name),'utf8'));
const oldCertificate=read('./ten-prime-certificate.json');
const checkpoint=read('./five-input-extension.json');
const final=read('./five-input-final.json');
const middle=read('./five-input-ranges/fields-0575-0824.json');
const answers=[...checkpoint.results,...middle.results,...final.results];
assert.deepEqual(middle.range,[575,825]);
assert.deepEqual(final.range,[825,2519]);
assert.equal(answers.length,checkpoint.cover.length);
assert(answers.every((r,i)=>r.i===i && r.status==='closed'));
function runField(index) {
    const expected=answers[index];
    const triple=checkpoint.cover[index].triple;
    function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
    function pair(a,b){const common=gcd(a,b);return a/common*(b/common);}
    const classes=triple.map(([h,d])=>pair(
        factor(h).reduce((v,[p,e])=>e%2?v*BigInt(p):v,1n),BigInt(d)));
    assert.equal(new Set(classes.map(String)).size,3);
    const fields=[[0,1],[0,2],[1,2]].map(([a,b])=>String(pair(classes[a],classes[b])));
    assert.deepEqual(fields,expected.D);
    assert([0,1,2].includes(expected.firstIndex));
    const row={X:triple.map(p=>p[0]),ds:triple.map(p=>p[1]),D:fields,
        per:fields.map((_,i)=>i===expected.firstIndex?0:1)};
    const actual=firstSieve(row,65000,850,100000,balancedOrbits,false);
    for(const [name,value] of Object.entries(actual)) assert.deepEqual(value,expected[name]);
}

function sourcePools(source, primes) {
    function gcd(a,b) {
        while(b) { const r=a%b; a=b; b=r; }
        return a;
    }
    function gcdWide(a,b) {
        while(b) { const r=a%b; a=b; b=r; }
        return a;
    }
    const heightsByPair=new Map();
    let rows=0, boundedDivisors=0;
    for(const line of source.trim().split('\n')) {
        const values=line.split(/\s+/).map(Number);
        const [a,b]=values;
        if(values.length!==2 || !Number.isSafeInteger(a) || !Number.isSafeInteger(b) ||
           a<=0 || a>b || !Number.isSafeInteger(a+b) || gcd(a,b)!==1)throw Error('source row');
        rows++;
        const sum=a+b;
        for(const denominator of a===b?[a]:[b,a]) {
            if(sum<=2*denominator)continue;
            const factors=[];
            let first=sum,second=sum-denominator;
            for(const p of primes) {
                let exponent=0;
                while(first%p===0){first/=p;exponent++;}
                while(second%p===0){second/=p;exponent++;}
                if(exponent)factors.push([p,exponent]);
            }
            if(first!==1 || second!==1)throw Error('source outside prime set');
            const upper=sum-2*denominator;
            function visit(index,divisor) {
                if(index<factors.length) {
                    const [p,e]=factors[index];
                    for(let j=0;j<=e;j++) {
                        visit(index+1,divisor);
                        if(divisor>Math.floor(upper/p))break;
                        divisor*=p;
                    }
                    return;
                }
                boundedDivisors++;
                if(divisor%denominator!==sum%denominator)return;
                const u=(sum-divisor)/denominator;
                if(u<2)return;
                const product=BigInt(u)*BigInt(sum-denominator),d=BigInt(divisor);
                if(product%d)return;
                const v=product/d;
                if(v<=BigInt(u))throw Error('factor ordering');
                const h=gcdWide(BigInt(u-1),v-1n);
                const A=Number(BigInt(u-1)/h),B=Number((v-1n)/h),height=Number(h);
                if(![A,B,height].every(Number.isSafeInteger))throw Error('pool range');
                const key=A+','+B;
                if(!heightsByPair.has(key))heightsByPair.set(key,{a:A,b:B,heights:new Set()});
                heightsByPair.get(key).heights.add(height);
            }
            visit(0,1);
        }
    }
    const pools=[];
    let heightRows=0;
    for(const {a,b,heights} of heightsByPair.values()) {
        heightRows+=heights.size;
        if(heights.size>=5)pools.push([a,b,[...heights].sort((u,v)=>u-v)]);
    }
    pools.sort((u,v)=>u[0]-v[0] || u[1]-v[1]);
    return {pools,counts:{rows,boundedDivisors,pairs:heightsByPair.size,heightRows,retained:pools.length}};
}
function buildFiveGroups(pools,primes) {
    const groups=[],divisorCache=new Map();
    function divisors(height) {
        if(divisorCache.has(height))return divisorCache.get(height);
        let value=height,ds=[1];
        for(let p=2;p*p<=value;p+=p===2?1:2) {
            if(value%p)continue;
            const first=ds.slice();
            let power=1;
            while(value%p===0){value/=p;power*=p;for(const d of first)ds.push(d*power);}
        }
        if(value>1)ds=ds.concat(ds.map(d=>d*value));
        divisorCache.set(height,ds);
        return ds;
    }
    function root(value) {
        if(value<2n)return value;
        let r=1n<<BigInt(Math.ceil(value.toString(2).length/2));
        for(;;){const s=(r+value/r)/2n;if(s>=r)return r;r=s;}
    }
    for(const [a,b,heights] of pools) {
        const byDivisor=new Map();
        for(const h of heights) {
            let n=(1n+BigInt(a)*BigInt(h))*(1n+BigInt(b)*BigInt(h)),d=1n;
            for(const prime of primes) {
                const p=BigInt(prime);
                let e=0;
                while(n%p===0n){n/=p;e++;}
                if(e%2)d*=p;
            }
            if(root(n)**2n!==n || d>BigInt(Number.MAX_SAFE_INTEGER))throw Error('multiplier');
            for(const g of divisors(h)) {
                if(!byDivisor.has(g))byDivisor.set(g,[]);
                byDivisor.get(g).push([h,Number(d)]);
            }
        }
        for(const [g,rows] of byDivisor)if(rows.length>=5)groups.push({a,b,g,rows});
    }
    return groups;
}
function enumerateFive(groups,callback) {
    const moduli=[8,9,5,7,11,13,16,17,19,23,25,27,29,31,32,37,41,43,47,49,53,59,61];
    const caches=moduli.map(()=>new Map());
    const all=(1n<<61n)-1n;
    let regions=0,branches=0,failures=0,frontier=0;
    function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
    function mask(i,h,d) {
        const m=moduli[i],key=(d%m)*m+h%m;
        if(caches[i].has(key))return caches[i].get(key);
        const residues=new Uint8Array(m);
        for(let z=0;z<m;z++)residues[(d%m)*z*z%m]=1;
        let result=0n;
        for(let c=0;c<m;c++)if(residues[(1+(h%m)*c)%m])result|=1n<<BigInt(c);
        caches[i].set(key,result);
        return result;
    }
    for(const group of groups) {
        const {g,rows}=group;
        if(rows.length<5)continue;
        regions++;
        const masks=rows.map(([h,d])=>moduli.map((_,i)=>mask(i,h/g,d)));
        const current=Array.from({length:6},()=>moduli.map(()=>all)),chosen=[];
        function visit(first,depth,common) {
            for(let i=first;i<=rows.length-(5-depth);i++) {
                branches++;
                let possible=true;
                for(let m=0;m<moduli.length;m++){
                    current[depth+1][m]=current[depth][m]&masks[i][m];
                    if(current[depth+1][m]===0n){possible=false;break;}
                }
                if(!possible){failures++;continue;}
                const next=gcd(common,rows[i][0]);chosen[depth]=i;
                if(depth<4){visit(i+1,depth+1,next);continue;}
                if(next!==g)continue;
                frontier++;
                callback(group,chosen);
            }
        }
        visit(0,0,0);
    }
    return {regions,branches,failures,frontier};
}
function classifyAllFive(groups, oldCertificate, checkpoint, answers, enumerateFive) {
    const key=triple=>triple.map(p=>p.join(',')).join(';');
    const known=new Map(oldCertificate.triples.map((triple,index)=>[key(triple),index]));
    const scaled=new Map();
    for(const transfer of checkpoint.affine_transfers) {
        const old=oldCertificate.triples[transfer.index],alpha=BigInt(transfer.alpha);
        if(alpha<=0n || transfer.beta!=='0' || !transfer.triple.every(([h,d],i)=>
            BigInt(h)===alpha*BigInt(old[i][0]) && d===old[i][1]))throw Error('invalid scaling');
        scaled.set(key(transfer.triple),transfer);
    }
    const remaining=new Map(checkpoint.remaining_five_sets.map((row,index)=>[row.join(','),index]));
    const assigned=new Array(remaining.size).fill(-1);
    for(let i=0;i<checkpoint.cover.length;i++) {
        for(const r of checkpoint.cover[i].rows) {
            if(!Number.isInteger(r)||r<0||r>=assigned.length||assigned[r]!==-1)throw Error('cover repeat');
            assigned[r]=i;
        }
    }
    if(assigned.some(i=>i<0))throw Error('incomplete selected cover');
    const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a;};
    function root(n){if(n<2n)return n;let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const s=(r+n/r)/2n;if(s>=r)return r;r=s;}}
    function valid(points,c) {
        if(c<=0n)return false;
        return points.every(([h,d])=>{
            const n=1n+BigInt(h)*c,v=BigInt(d);
            return n%v===0n && root(n/v)**2n*v===n;
        });
    }
    function factor(n) {
        const f=[];
        for(let p=2;p*p<=n;p+=p===2?1:2) {
            if(n%p)continue;
            let e=0;
            while(n%p===0){n/=p;e++;}
            f.push([p,e]);
        }
        if(n>1)f.push([n,1]);
        return f;
    }
    const kernelCache=new Map(),splitCache=new Map();
    function squareClass(h,d) {
        if(!kernelCache.has(h))kernelCache.set(h,factor(h).reduce((v,[p,e])=>e%2?v*BigInt(p):v,1n));
        const a=kernelCache.get(h),b=BigInt(d),g=gcd(a,b);
        return a/g*(b/g);
    }
    function split(pair) {
        const header=key(pair);
        if(splitCache.has(header))return splitCache.get(header);
        const a=BigInt(pair[0][0]),b=BigInt(pair[1][0]),gap=b-a;
        if(gap<=0n)throw Error('height order');
        let divisors=[1n];
        for(const [p,e] of factor(Number(gap))) {
            const old=divisors.slice();
            let power=1n;
            for(let j=1;j<=2*e;j++){power*=BigInt(p);for(const v of old)divisors.push(v*power);}
        }
        const solutions=[];
        for(const r of divisors) {
            const s=gap*gap/r;
            if(r>s || (r+s)%2n)continue;
            const numerator=r+s-2n*a-2n*b,den=4n*a*b;
            if(numerator<=0n || numerator%den)continue;
            const c=numerator/den;
            if(valid(pair,c))solutions.push(c);
        }
        splitCache.set(header,solutions);
        return solutions;
    }
    const counts={old:0,split:0,scaled:0,new:0};
    const table={first_only:0,second_only:0,both_duplicates:0,empty:0,distinct:0};
    const positives=new Map(),seen=new Set();
    const local=enumerateFive(groups,(group,indices)=>{
        const points=indices.map(i=>[group.rows[i][0]/group.g,group.rows[i][1]]),triples=[];
        for(let i=0;i<3;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<5;k++)triples.push([points[i],points[j],points[k]]);
        let solutions=null;
        for(const triple of triples) {
            const index=known.get(key(triple));
            if(index===undefined)continue;
            const result=oldCertificate.results[index];
            if(result.status!=='closed')throw Error('old certificate');
            solutions=result.solutions.map(BigInt);
            counts.old++;
            break;
        }
        if(solutions===null) {
            const classes=points.map(([h,d])=>squareClass(h,d));
            for(let i=0;i<4&&solutions===null;i++)for(let j=i+1;j<5;j++)if(classes[i]===classes[j]){
                solutions=split([points[i],points[j]]);
                counts.split++;
                break;
            }
        }
        if(solutions===null)for(const triple of triples) {
            const t=scaled.get(key(triple));
            if(!t)continue;
            const a=BigInt(t.alpha),r=oldCertificate.results[t.index];
            if(r.status!=='closed')throw Error('scaled certificate');
            solutions=r.solutions.map(BigInt).filter(v=>v%a===0n).map(v=>v/a);
            counts.scaled++;
            break;
        }
        if(solutions===null) {
            const rowKey=[group.a,group.b,group.g,...indices.flatMap(i=>group.rows[i])].join(',');
            const r=remaining.get(rowKey);
            if(r===undefined||seen.has(r))throw Error('unaccounted five-set');
            seen.add(r);
            const i=assigned[r],t=checkpoint.cover[i].triple,answer=answers[i];
            if(!t.every(p=>points.some(q=>p[0]===q[0]&&p[1]===q[1])))throw Error('containment');
            if(answer.i!==i || answer.status!=='closed')throw Error('open calculation '+i);
            solutions=answer.solutions.map(BigInt);
            counts.new++;
        }
        const actual=[...new Set(solutions.filter(c=>valid(points,c)).map(String))];
        const g=BigInt(group.g),first=String(g*BigInt(group.a)),second=String(g*BigInt(group.b));
        if(!actual.length)table.empty++;
        else if(actual.length===1 && actual[0]===first)table.first_only++;
        else if(actual.length===1 && actual[0]===second)table.second_only++;
        else if(actual.length===2 && actual.includes(first)&&actual.includes(second))table.both_duplicates++;
        else {
            table.distinct++;
            for(const s of actual)if(s!==first&&s!==second) {
                const c=BigInt(s),rho=gcd(g,c);
                const abc=[g*BigInt(group.a)/rho,g*BigInt(group.b)/rho,c/rho].map(String);
                const record=positives.get(abc.join(','))||{abc,inputs:new Set()};
                for(const [h] of points)record.inputs.add(String(BigInt(h)*rho));
                positives.set(abc.join(','),record);
            }
        }
    });
    if(seen.size!==remaining.size)throw Error('unvisited unresolved five-sets');
    return {local,counts,table,positive:[...positives.values()].map(p=>({abc:p.abc,inputs:[...p.inputs]}))};
}

function project() {
    const archive=fs.readFileSync(here('./ten-prime-source.tsv.gz.b64'),'utf8');
    const raw=gunzipSync(Buffer.from(archive,'base64'));
    const digest=createHash('sha256').update(raw).digest('hex');
    assert.equal(digest,oldCertificate.source.normalized_sha256);
    assert.equal(digest,checkpoint.source_sha256);
    const source=raw.toString('ascii');
    const computed=sourcePools(source,oldCertificate.primes);
    assert.deepEqual(computed.counts,final.pools);
    const groups=buildFiveGroups(computed.pools,oldCertificate.primes);
    assert.equal(groups.length,final.groups);
    const result=classifyAllFive(groups,oldCertificate,checkpoint,answers,enumerateFive);
    assert.deepEqual(result,final.projection);
    console.log(JSON.stringify({verdict:'complete',pools:computed.counts,...result}));
}
const mode=process.argv[2]??'--all';
if(mode==='--fields') {
    const first=Number(process.argv[3]),last=Number(process.argv[4]);
    assert(Number.isInteger(first)&&Number.isInteger(last)&&0<=first&&first<=last&&last<=answers.length);
    for(let index=first;index<last;index++)runField(index);
} else if(mode==='--projection-only') {
    project();
} else if(mode==='--all') {
    for(const [kind,count] of [['old',oldCertificate.results.length],['current',answers.length]]) {
        for(let first=0;first<count;first+=25) {
            const last=Math.min(first+25,count);
            const args=kind==='old'
                ? [here('./verify-ten-fields.mjs'),here('./ten-prime-certificate.json'),String(first),String(last)]
                : [fileURLToPath(import.meta.url),'--fields',String(first),String(last)];
            const child=spawnSync(process.execPath,['--max-old-space-size=192',...args],
                {encoding:'utf8',stdio:['ignore','ignore','inherit']});
            if(child.error)throw child.error;
            assert.equal(child.status,0,kind+' fields '+first+'..'+last);
        }
    }
    project();
} else {
    throw Error('Expected --all, --fields FIRST LAST, or --projection-only');
}

import assert from 'node:assert/strict';
import fs from 'node:fs';
import {fileURLToPath} from 'node:url';

function boundedPellBlock(lowKernels,highKernel,primeList,limit) {
    const found=[],neighbors=[],tally={fields:0,convergents:0,units:0,powers:0,oddSmooth:0};
    const P=primeList.map(BigInt);
    function root(d) {
        let v=BigInt(Math.floor(Math.sqrt(Number(d))));
        while((v+1n)*(v+1n)<=d)v++;
        while(v*v>d)v--;
        return v;
    }
    function extractSmooth(u) {
        let q=1n,top=1;
        for(let j=0;j<P.length;j++) {
            const p=P[j];
            if(u%p!==0n)continue;
            top=primeList[j];let odd=false;
            do{u/=p;odd=!odd}while(u%p===0n);
            if(odd)q*=p;
        }
        return u===1n?[q,top]:null;
    }
    for(const lk of lowKernels) {
        const d=lk*highKernel;
        if(d===1n)continue;
        tally.fields++;
        const s=root(d);
        let m=0n,v=1n,a=s,pp=0n,p=1n,qq=1n,q=0n,step=0,unit=false;
        for(;;) {
            [pp,p]=[p,a*p+pp];[qq,q]=[q,a*q+qq];step++;
            if(p>limit)break;
            m=v*a-m;v=(d-m*m)/v;
            if(v===1n&&step%2===0){unit=true;break;}
            a=(s+m)/v;
        }
        tally.convergents+=step;
        if(!unit)continue;
        if(p*p-d*q*q!==1n)throw Error('unit '+d);
        tally.units++;let X=p,Y=q;
        while(X<=limit) {
            tally.powers++;
            if(X%2n===1n) {
                const left=(X-1n)/2n,right=left+1n,s0=extractSmooth(left),s1=extractSmooth(right);
                if(s0&&s1){tally.oddSmooth++;neighbors.push([String(left),Math.max(s0[1],s1[1])]);
                    if(X>3n&&X%4n===3n){const x=(X-3n)/4n,d0=d%2n===0n?d/2n:2n*d;
                        found.push([String(x),String(d0),Math.max(s0[1],s1[1])]);}}
            }
            [X,Y]=[p*X+d*q*Y,p*Y+q*X];
        }
    }
    return {tally,found,neighbors};
}

function consecutivePools(neighbors,primes){
    const pools=new Map(),P=primes.map(BigInt);let divisorCount=0;
    for(const [ys] of neighbors){
        const y=BigInt(ys),n=y+1n;
        let v=y,ds=[1n];
        for(const p of P){
            let pe=1n;const n0=ds.length;
            while(v%p===0n){v/=p;pe*=p;for(let j=0;j<n0;j++)ds.push(ds[j]*pe);}
        }
        if(v!==1n)throw Error('non-smooth first summand');
        for(const a of ds){
            divisorCount++;const b=a+1n;if(n%b)continue;
            const top=y/a-1n;if(top<=0n||top%b)continue;
            const x=top/b,U=1n+a*x,V=1n+b*x;if(a*V!==y||b*U!==n)throw Error('ratio identity');
            let z=U*V,k=1n;for(const p of P){let bit=false;while(z%p===0n){z/=p;bit=!bit;}if(bit)k*=p;}if(z!==1n)throw Error('nonsmooth product');
            const key=String(a);if(!pools.has(key))pools.set(key,[]);pools.get(key).push([String(x),String(k)]);
        }
    }
    return {divisorCount,pools:[...pools].map(([a,rows])=>[a,rows.sort((x,y)=>BigInt(x[0])<BigInt(y[0])?-1:1)]).sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)};
}

function heightFactors(h) {
    const gcd=(a,b)=>{while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;};
    const pow=(a,e,n)=>{let r=1n;for(;e;e>>=1n,a=a*a%n)if(e&1n)r=r*a%n;return r;};
    function prime(n) {
        for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n]) {
            if(n%p===0n)return n===p;
        }
        let d=n-1n,k=0;while(d%2n===0n){d/=2n;k++;}
        for(const base of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n]){
            if(base%n===0n)continue;
            let u=pow(base%n,d,n);
            if(u===1n||u===n-1n)continue;
            let hit=false;for(let j=1;j<k;j++){u=u*u%n;if(u===n-1n){hit=true;break;}}
            if(!hit)return false;
        }
        return true;
    }
    function factor(n,out) {
        if(n===1n)return;
        if(prime(n)){out.push(n);return;}
        let g=1n;
        for(let c=1n;g===n||g===1n;c++) {
            let x=2n,y=2n;
            for(let j=0;j<500000;j++){
                x=(x*x+c)%n;y=(y*y+c)%n;y=(y*y+c)%n;g=gcd(x-y,n);
                if(g>1n)break;
            }
        }
        factor(g,out);factor(n/g,out);
    }
    if(h<1n||h>=2n**64n)throw Error('root domain');
    let n=h,pr=[];
    for(let p=2n;p<=199n&&p*p<=n;p+=(p===2n?1n:2n))while(n%p===0n){pr.push(p);n/=p;}
    factor(n,pr);const factors=new Map();
    for(const p of pr)factors.set(p,(factors.get(p)||0)+1);
    return [...factors];
}

function completeRoots(h,y0) {
    const factors=heightFactors(h);
    let modulus=1n,roots=[0n];
    function inverse(a,n){let u=1n,v=0n,b=n;while(b){const q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v];}if(a!==1n)throw Error('CRT');return (u%n+n)%n;}
    for(const [p,e] of factors) {
        const m=p**BigInt(e);let signs=[1n,m-1n];
        if(p===2n&&e>=3)signs.push(1n+m/2n,m/2n-1n);
        signs=[...new Set(signs.map(t=>(t*y0)%m))];
        const inv=inverse(modulus%m,m),joined=[];
        for(const r of roots)for(const s of signs)joined.push(r+modulus*((((s-r)*inv)%m+m)%m));
        roots=joined;modulus*=m;
    }
    if(modulus!==h||new Set(roots.map(String)).size!==roots.length)throw Error('incomplete roots');
    return roots;
}
function certifyInputFactors(pools, splitFactors, minimumRows=5) {
    const visited=new Map([['2',true]]),used=new Set(),witness=[];
    function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a<0n?-a:a;}
    function pow(a,n,m){let r=1n;for(;n;n>>=1n,a=a*a%m)if(n&1n)r=r*a%m;return r;}
    function validate(p) {
        if(visited.has(String(p)))return;
        if(p<2n)throw Error('bad prime');
        const factors=splitFactors(p-1n,1n);
        if(factors.reduce((a,[q,e])=>a*q**BigInt(e),1n)!==p-1n)throw Error('p-1 factorization');
        for(const [q] of factors)validate(q);
        const cert=[];
        for(const [q] of factors){
            let a=2n;
            while(a<p&&(pow(a,p-1n,p)!==1n||gcd(pow(a,(p-1n)/q,p)-1n,p)!==1n))a++;
            if(a===p)throw Error('Lucas test failed at '+p);
            cert.push([String(q),String(a)]);
        }
        visited.set(String(p),true);witness.push([String(p),cert]);
    }
    let heights=0;
    for(const [,rows] of pools)if(rows.length>=minimumRows)for(const [h] of rows){
        const n=BigInt(h),fs=splitFactors(n,1n);
        if(fs.reduce((a,[q,e])=>a*q**BigInt(e),1n)!==n)throw Error('height factorization');
        for(const [p] of fs){used.add(String(p));validate(p);}
        heights++;
    }
    return {heights,direct:used.size,certified:visited.size,maxPrime:[...used].map(BigInt).reduce((a,b)=>a>b?a:b,0n).toString(),maxWitness:witness.flatMap(e=>e[1]).reduce((a,[,v])=>Math.max(a,Number(v)),0)};
}

function positiveRegular(pools) {
 const models=[],counts={tested:0,fullBigintTests:0};
 function rt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
 for(const [str,rows] of pools){
    const a=BigInt(str),b=a+1n,R=rows.map(v=>v.map(BigInt));
    const regulars=R.map(([x])=>a+b+a*b*x);
    const data=R.map(([h,d])=>({h,d}));
    for(let j=0;j<R.length;j++){
       const c=regulars[j],xs=[];
       for(const {h,d} of data){
           counts.tested++;
           const n=1n+c*h;if(n%d)continue;counts.fullBigintTests++;
           const z=n/d,u=rt(z);if(u*u===z)xs.push(String(h));
       }
       if(xs.length>=3)models.push({abc:[String(a),String(b),String(c)],xs});
    }
 }
 return {counts,models};
}

function boundedCoefficientSearch(pools, bound, minimum, getRoots, globalLower=0n) {
    const models=[],audit=[];
    const mods=[64n,63n,65n];
    const squares=mods.map(m=>{const val=new Uint8Array(Number(m));for(let i=0n;i<m;i++)val[Number(i*i%m)]=1;return val;});
    function root(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
    function passes(h,d,c){
        const n=1n+h*c;if(n%d)return false;const q=n/d;
        for(let j=0;j<mods.length;j++)if(!squares[j][Number(q%mods[j])])return false;
        const v=root(q);return v*v===q;
    }
    if(globalLower<0n||bound<=globalLower||bound>BigInt(Number.MAX_SAFE_INTEGER))throw Error('bounded numeric keys');
    for(const input of pools) {
        let a,b,rr,str;
        if(Array.isArray(input)) {
            [str,rr]=input; a=BigInt(str); b=a+1n;
        } else {
            a=BigInt(input.a); b=BigInt(input.b); rr=input.rows; str=input.a+','+input.b;
        }
        if(rr.length<minimum)continue;
        const rows=rr.map(([sh,sd])=>{
            const h=BigInt(sh),d=BigInt(sd),prod=(1n+a*h)*(1n+b*h),mul=root(prod/d);
            if(d*mul*mul!==prod)throw Error('kernel factor');
            const roots=getRoots(h,mul);
            for(const r of roots)if((d*r*r-1n)%h)throw Error('quadratic root');
            const Y=root((1n+bound*h)/d);
            const starts=roots.map(r=>r||h).filter(r=>r<=Y);
            const events=starts.reduce((n,r)=>n+1n+(Y-r)/h,0n);
            return {h,d,starts,Y,events};
        });
        rows.sort((x,y)=>x.events>y.events?-1:x.events<y.events?1:0);
        const heavy=rows.slice(0,minimum-1),light=rows.slice(minimum-1);
        const total=light.reduce((n,q)=>n+q.events,0n);
        const slabs=Math.max(1,Math.ceil(Number(total)/120000));
        let visits=0,distinct=0;
        for(let slab=0;slab<slabs;slab++){
            const low=globalLower+(bound-globalLower)*BigInt(slab)/BigInt(slabs),high=globalLower+(bound-globalLower)*BigInt(slab+1)/BigInt(slabs);
            const counts=new Map();
            for(const {h,d,starts} of light){
                const minY=root((1n+low*h)/d)+1n,maxY=root((1n+high*h)/d);
                if(maxY<minY)continue;
                for(const first of starts){
                    let y=first;if(y<minY)y+=((minY-y+h-1n)/h)*h;
                    if(y>maxY)continue;
                    let c=(d*y*y-1n)/h,step=2n*d*y+d*h;
                    for(;y<=maxY;y+=h){if(c<=low||c>high)throw Error('window');visits++;const key=Number(c);counts.set(key,(counts.get(key)||0)+1);c+=step;step+=2n*d*h;}
                }
            }
            distinct+=counts.size;
            for(const [num,k] of counts){
                const c=BigInt(num);if(c===a||c===b)continue;let found=k,left=heavy.length;
                for(const {h,d} of heavy){left--;if(passes(h,d,c))found++;if(found+left<minimum)break;}
                if(found<minimum)continue;
                const xs=rr.filter(([h,d])=>passes(BigInt(h),BigInt(d),c)).map(r=>r[0]);
                if(xs.length!==found)throw Error('count reconstruction');
                models.push({abc:[String(a),String(b),String(c)],xs});
            }
        }
        audit.push({a:str,rows:rows.length,events:visits,coefficients:distinct,blocks:slabs});
    }
    return {models,audit};
}
function boundedPrimitivePairs(neighbors,cap,primes) {
    const P=primes.map(BigInt),pool=[],gcd=(a,b)=>b?gcd(b,a%b):a;
    for(let a=1;a<cap;a++)for(let b=a+1;b<=cap;b++)if(gcd(a,b)===1){
        const A=BigInt(a),B=BigInt(b),D=B-A,seq=[];
        for(const [sz] of neighbors) {
            const z=BigInt(sz),n=z*D-A,ab=A*B;
            if(n<=0n||n%ab)continue;
            const h=n/ab;
            let val=(1n+A*h)*(1n+B*h),d=1n;
            for(const p of P){let odd=false;while(val%p===0n){val/=p;odd=!odd;}if(odd)d*=p;}
            if(val!==1n)throw Error('unsupported raw factor');
            seq.push([String(h),String(d)]);
        }
        if(seq.length)pool.push({a,b,rows:seq});
    }
    return pool;
}

function regularSmallPairs(pools) {
 const models=[],counts={tested:0,fullBigintTests:0};
 function rt(n){if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){const y=(x+n/x)/2n;if(y>=x)return x;x=y;}}
 for(const {a:aa,b:bb,rows} of pools){
    const a=BigInt(aa),b=BigInt(bb),R=rows.map(v=>v.map(BigInt));
    const regulars=R.map(([x])=>a+b+a*b*x);
    const data=R.map(([h,d])=>({h,d}));
    for(let j=0;j<R.length;j++){
       const c=regulars[j],xs=[];
       for(const {h,d} of data){
           counts.tested++;
           const n=1n+c*h;if(n%d)continue;counts.fullBigintTests++;
           const z=n/d,u=rt(z);if(u*u===z)xs.push(String(h));
       }
       if(xs.length>=3)models.push({abc:[String(a),String(b),String(c)],xs});
    }
 }
 return {counts,models};
}

const primes=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97];
const read=name=>fs.readFileSync(fileURLToPath(new URL(name,import.meta.url)),'utf8');
const txt=read('./consecutive-neighbors-97.txt');
const receipt=JSON.parse(read('./consecutive-97-receipt.json'));
const oddMax=19182937474703818751n;
const stored=txt.trimEnd().split('\n').map(BigInt);
assert(stored.every((v,i)=>v>0n&&(!i||v>stored[i-1])));
assert.equal(stored.length,13374);
assert.equal(2n*stored.at(-1)+1n,oddMax);
function powerset(k){return k.reduce((a,p)=>a.concat(a.map(d=>d*BigInt(p))),[1n]);}
function source(){
    const lo=powerset(primes.slice(0,15)),hi=powerset(primes.slice(15));
    const totals={},neighbors=[];
    for(const d of hi){
        const z=boundedPellBlock(lo,d,primes,oddMax);
        for(const [k,v] of Object.entries(z.tally))totals[k]=(totals[k]||0)+v;
        for(const [y] of z.neighbors)neighbors.push(BigInt(y));
    }
    neighbors.sort((a,b)=>a<b?-1:a>b?1:0);
    assert.deepEqual(neighbors,stored);
    assert.deepEqual(totals,receipt.pell);
}
function project(){
    const p=consecutivePools(stored.map(x=>[String(x)]),primes);
    assert.equal(p.divisorCount,receipt.divisors);
    assert.equal(p.pools.length,receipt.pairs);
    assert.equal(p.pools.reduce((n,r)=>n+r[1].length,0),receipt.heights);
    assert.deepEqual(certifyInputFactors(p.pools,heightFactors),receipt.factorAudit);
    assert.deepEqual(positiveRegular(p.pools),receipt.regular);
    const small=boundedPrimitivePairs(stored.map(x=>[String(x)]),64,primes);
    const same=regularSmallPairs(small);
    assert.equal(small.length,receipt.affineSmall.pairs);
    assert.equal(small.reduce((s,p)=>s+p.rows.length,0),receipt.affineSmall.heights);
    assert.deepEqual(same.counts,receipt.affineSmall.counts);
    assert.equal(same.models.length,receipt.affineSmall.atLeastThree);
    assert.deepEqual(same.models.filter(q=>q.xs.length>=4),receipt.affineSmall.models);
    assert.deepEqual(boundedCoefficientSearch(p.pools,1000000000000n,5,completeRoots),receipt.bounded);
    assert.deepEqual(boundedCoefficientSearch(p.pools,100000000000000n,5,completeRoots,1000000000000n),receipt.aboveTrillion);
    console.log(JSON.stringify({pairs:p.pools.length,regular:receipt.regular.models.filter(m=>m.xs.length>=4),bounded:receipt.bounded.models}));
}
export {boundedCoefficientSearch, completeRoots, heightFactors, certifyInputFactors};
if(process.argv[1] && fs.existsSync(process.argv[1]) && fs.realpathSync(process.argv[1])===fileURLToPath(import.meta.url)) {
const mode=process.argv[2]??'--all';
if(mode==='--all'||mode==='--source')source();
if(mode==='--all'||mode==='--projection')project();
if(!['--all','--source','--projection'].includes(mode))throw Error('use --all, --source, or --projection');
}

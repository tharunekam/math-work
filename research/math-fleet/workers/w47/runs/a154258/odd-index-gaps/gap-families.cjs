const spectrum=require('./gap-spectrum.cjs');
function certifyFamilies(spectrum) {
    const gaps=spectrum(40,101,100).gaps;
    const o=spectrum(40,101,100,true);
    const f=[0n,1n];for(let i=2;i<=80;++i) f.push(f[i-1]+f[i-2]);
    const inRange=(p)=>p!==null;
    const forms=[];
    function evaluate([a,b],j) {
        if(a===null) return f[3*j+b]**2n;
        if(b===null) return f[6*j+a]+1n;
        return f[6*j+a]+f[3*j+b]**2n;
    }
    let closest=o.top;
    for(const gap of gaps){
        const chosen=[];
        for(const [tag,coordinates] of [['left',gap.lo],['right',gap.hi]]){
            const x=coordinates.map(BigInt),reps=gap[tag],rail=reps.find(e=>e.includes(null));
            if(tag==='left' && rail)throw Error('a lower rail is not isolated');
            const related=e=>rail && (rail[0]!==null?e[0]===rail[0]:e[1]===rail[1]);
            const checkDistance=y=>{
                let diff=o.sub(y,x);if(o.cmp(diff,[0n,0n])<0)diff=o.scl(diff,-1);
                if(o.cmp(o.scl(diff,1000),o.one)<=0)throw Error('endpoint isolation failed');
                if(o.cmp(diff,closest)<0)closest=diff;
            };
            for(const point of o.points){
                if(o.cmp(point.z,x)===0||point.expressions.every(related))continue;
                checkDistance(point.z);
            }
            for(const [rails,width] of [[o.railsA,o.tailB],[o.railsB,o.tailA]]){
                for(const r of rails){
                    if(o.cmp(r,x)===0 && rail)continue;
                    const upper=o.add(r,width);
                    if(o.cmp(r,x)<=0&&o.cmp(x,upper)<=0)throw Error('unrelated omitted tail');
                    checkDistance(r);checkDistance(upper);
                }
            }
            chosen.push(rail||reps.find(e=>e.every(inRange)));
        }
        const [left,right]=chosen,samples=[];
        for(let j=2;j<=9;j++)samples.push([evaluate(left,j),evaluate(right,j)]);
        for(let j=0;j<4;j++)for(let t=0;t<2;t++)
            if(samples[j+4][t]!==18n*samples[j+3][t]-18n*samples[j+1][t]+samples[j][t])
                throw Error('recurrence check');
        forms.push({left,right,limitingRatio:gap.ratio,firstFourPairs:samples.slice(0,4).map(v=>v.map(String))});
    }
    // F24+1 is the right neighbor bound for every left endpoint through F24.
    const stop=f[24]+1n, values=new Set();
    for(let s=2;s<=24;s++)for(let t=2;t<=12;t++)
        if((s%3||t%3)&&f[s]+f[t]**2n<=stop)values.add(f[s]+f[t]**2n);
    const sorted=[...values].sort((a,b)=>a<b?-1:a>b?1:0),exceptions=[];
    if(sorted.at(-1)!==stop||f[25]<=stop||f[13]**2n<=stop)throw Error('finite endpoint bound');
    for(let j=0;j<=3;j++){
        const actual=sorted.slice(0,-1).flatMap((x,i)=>
            f[6*j]<x&&x<=f[6*j+6]&&101n*x<100n*sorted[i+1]?[[x,sorted[i+1]]]:[]);
        const expected=new Set(j>=2?forms.map(r=>[evaluate(r.left,j),evaluate(r.right,j)].join(',')):[]);
        const extras=[];
        for(const v of actual) {
            if(!expected.delete(v.join(',')))extras.push(v.map(String));
        }
        if(expected.size || extras.length!==[6,31,1,0][j])throw Error('bottom shell discrepancy');
        exceptions.push(...extras);
    }
    if(exceptions.length!==38||forms.length!==45)throw Error('classification count');
    return {threshold:'101/100',firstRecurringShell:2,periodInFibonacciIndices:6,
        recurrence:'X_(j+4) = 18 X_(j+3) - 18 X_(j+1) + X_j',
        coordinateConvention:'[a,b] means F_(6j+a)+F_(3j+b)^2. [a,null] means F_(6j+a)+1. [null,b] means F_(3j+b)^2.',
        provedEndpointIsolation:'greater than 1/1000',minimumUnrelatedTruncatedPointOrTailEndpointTimesFive:closest.map(String),
        explicitFiniteExceptions:exceptions,recurringFamilies:forms};
}

console.log(JSON.stringify(certifyFamilies(spectrum),null,2));

function experiment(p){
    const radix=3*p;
    const row=Array.from({length:p},(_,x)=>x+radix*((x*x)%p)+radix**2*(((x*x)%p*x)%p)).sort((a,b)=>a-b);
    const tripleSums=new Set();
    for(let k=0;k<p;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++) {
        const s=row[i]+row[j]+row[k];
        if(tripleSums.has(s))throw new Error("three-sum collision");
        tripleSums.add(s);
    }
    const out=[];
    for(let m=4;2*m<=p;m*=2){
        const hi=row[m/2-1],last=row[2*m-1];
        if(last<2*row[m-1])continue;
        for(const den of [3,4,5,7,11]){
            const H=Math.floor(hi/den);
            if(!H)continue;
            const anchorCount=row.filter(a=>a<=H).length;
            const cellCap=Math.floor(2*H/anchorCount);
            const cells=new Map();
            for(let j=m/2;j<m;j++)for(let i=m/2;i<=j;i++){
                const s=row[i]+row[j],idx=Math.floor(s/H);
                if(!cells.has(idx))cells.set(idx,[]);
                cells.get(idx).push([row[i],row[j]]);
            }
            const gaps=row.slice(m/2,2*m).map((a,i)=>a-row[m/2-1+i]);
            for(const d of [...new Set([...gaps,Math.floor(H/4),Math.floor(H/8),Math.floor(H/16)])]){
                if(d<=0||4*d>H)continue;
                const S=gaps.reduce((sum,g)=>sum+(g>d?g:0),0);
                let deficient=0,goodPairs=0,actual=0;
                const signed=new Set();
                for(const [idx,pairs] of cells){
                    if(pairs.length>cellCap)throw Error("anchoring");
                    const lo=(idx-1)*H,hi=idx*H;
                    const points=row.filter(x=>lo<=x&&x<hi);
                    if(4*d*points.length<H){
                        deficient++;
                        let charge=0;
                        for(let i=m/2-1;i<2*m-1;i++){
                            const u=row[i],v=row[i+1];
                            if(v-u>d)charge+=Math.max(0,Math.min(hi,v)-Math.max(lo,u));
                        }
                        if(2*charge<H)throw Error("deficient charge");
                    }else{
                        goodPairs+=pairs.length;
                        for(const [a,b] of pairs)for(const x of points){
                            if(!(b<x&&0<a+b-x&&a+b-x<2*H))throw Error("signed range");
                            if(signed.has(a+b-x))throw Error("signed injectivity");
                            signed.add(a+b-x);actual++;
                        }
                    }
                }
                const pairs=(m/2)*(m/2+1)/2;
                const estimate=Math.max(0,pairs-cellCap*Math.floor(2*S/H))*Math.ceil(H/(4*d));
                if(2*S<deficient*H||actual<estimate)throw Error("mass inequality");
                out.push({m,H,d,anchorCount,cellCap,S,deficient,goodPairs,actual,estimate});
            }
        }
    }
    return {prime:p,triples:tripleSums.size,tests:out};
}

const primes=[47,61,79,101,127,137,149,167];
const summaries=primes.map(p=>{
    const {triples,tests}=experiment(p);
    return {prime:p,distinct_three_sums:triples,cell_threshold_tests:tests.length,
        tests_with_deficient_cells:tests.filter(t=>t.deficient>0).length,
        nontrivial_lower_bounds:tests.filter(t=>t.estimate>0).length,
        best:tests.reduce((a,b)=>b.estimate>a.estimate?b:a)};
});
console.log(JSON.stringify(summaries,null,2));

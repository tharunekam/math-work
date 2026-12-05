function tuples(row,k,lo=0){
    if(!k)return [[]];
    const out=[];
    for(let i=lo;i<row.length;i++)for(const rest of tuples(row,k-1,i))out.push([row[i],...rest]);
    return out;
}
function signedIncidence(row){
    const groups=Array.from({length:5},(_,k)=>tuples(row,k));
    const stats=[];
    for(let u=0;u<=4;u++)for(let v=0;u+v<=4;v++){
        if(!u&&!v)continue;
        const seen=new Set();
        let records=0;
        for(const p of groups[u])for(const n of groups[v]){
            if(p.some(a=>n.includes(a)))continue;
            records++;
            const z=p.reduce((a,x)=>a+x,0)-n.reduce((a,x)=>a+x,0);
            for(const [sg,side] of [[1,p],[-1,n]])for(const a of new Set(side)){
                const key=sg+":"+a+":"+z;
                if(seen.has(key))throw Error("two reduced signed records have the same marked vertex");
                seen.add(key);
            }
        }
        stats.push({u,v,records,marked:seen.size});
    }
    return stats;
}
function maskTriples(xs){
    const sums=new Set();
    for(let k=0;k<xs.length;k++)for(let j=0;j<=k;j++)for(let i=0;i<=j;i++){
        const s=xs[i]+xs[j]+xs[k];
        if(sums.has(s))return null;
        sums.add(s);
    }
    return sums;
}
function parameters(m){
    const B=1+m+m*(m+1)/2,V=m*(m+1)*(m+2)/6;
    const R=8*B*B+V*B,q=m+1,L=6*R+1;
    return {B,V,R,q,L,Q:q*L};
}
function transplant(prefix,tail){
    if(!maskTriples(prefix)||!maskTriples(tail))throw Error("non-B3 input");
    const {R,q,L,Q}=parameters(prefix.length),mod=BigInt(q),scale=BigInt(Q);
    const residues=prefix.map(a=>Number(a%mod));
    let t=0;while(residues.includes(t))t++;
    let C=prefix.at(-1)+1n;while(Number(C%mod)!==t)C++;
    const placed=[...prefix],offsets=[];
    for(const a of tail){
        let r=0;
        while(r<=R&&!maskTriples([...placed,C+scale*a+mod*BigInt(r)]))r++;
        if(r>R)throw Error("ran out of offsets");
        const b=C+scale*a+mod*BigInt(r);
        if(b<=placed.at(-1))throw Error("ordering");
        placed.push(b);offsets.push(r);
    }
    if(!maskTriples(placed))throw Error("final collision");
    function price(xs){
        return xs.reduce(([n,d],a,i)=>{
            const cube=BigInt(i+1)**3n;return a*d>n*cube?[a,cube]:[n,d];
        },[0n,1n]);
    }
    const [n,d]=price(placed),[pn,pd]=price(prefix),[an,ad]=price(tail);
    if(n*pd>pn*d && n*ad>scale*an*d)throw Error("price exceeds the uniform theorem");
    return {prefix:prefix.map(String),tail:tail.map(String),R,q,L,Q,offsets,final_max:String(placed.at(-1))};
}
function test(){
    const tail=[0,3,18,26,43,107,160,263,386,602,874,1185,1495,1854,2292,2714];
    const overlapRows=[
        [0,1,4,13,40,121],
        [0,3,18,26,43,107],
        [0,4,5,23,44,55]
    ];
    const trials=[];
    for(const source of overlapRows)for(let m=2;m<=6;m++){
        const scale=BigInt(parameters(m).Q);
        for(const stretch of [1n,2n,3n,17n,10n**24n]){
            const p=source.slice(0,m).map(x=>scale*stretch*BigInt(x));
            const t=tail.map(BigInt);
            trials.push(transplant(p,t));
        }
    }
    const records=signedIncidence(tail);
    return {signed_incidence:records,transplants:trials};
}

console.log(JSON.stringify(test(),null,2));

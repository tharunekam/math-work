const spectrum=require('./gap-spectrum.cjs');
function attest(spectrum) {
    const close=spectrum(40,201,200), selected=spectrum(40,101,100);
    const compare=([a,b],[c,d])=>{
        const v=b-d,u=2n*(a-c)+v;
        if(u>=0n && v>=0n)return Number(u+v>0n);
        if(u<=0n && v<=0n)return -Number(u+v<0n);
        const positive=u*u>5n*v*v ? u>0n:v>0n;
        return positive?1:-1;
    };
    const mul=([a,b],n)=>[a*n,b*n];
    const minus=([a,b],[c,d])=>[a-c,b-d];
    const one=[5n,0n],lambda=[25n,40n];  // φ⁶ = 5+8φ.
    for(const row of close.gaps){
        const l=row.lo.map(BigInt),r=row.hi.map(BigInt);
        // Values in the JSON are displayed times 5. Check endpoint distances >1/400.
        if(compare(mul(minus(l,one),400n),one)<=0 || compare(mul(minus(lambda,l),400n),one)<=0)
            throw Error("boundary margin failed");
        const disc=minus(mul(r,100n),mul(l,101n));
        const mag=compare(disc,[0n,0n])<0?mul(disc,-1n):disc;
        // |100v−101u| > 1/20, equivalently |v−1.01u| > 1/2000.
        if(compare(mul(mag,20n),one)<=0)throw Error("threshold margin failed");
    }
    const f=[0,1];while(f.length<=25)f.push(f.at(-1)+f.at(-2));
    const stop=f[24]+1;
    if(f[25]<=stop || f[13]**2<=stop || f[24]<20000)throw Error("invalid index bounds");
    const pts=new Set();
    for(let s=2;s<=24;s++)for(let t=2;t<=12;t++)
        if((s%3!==0||t%3!==0)&&f[s]+f[t]**2<=stop)pts.add(f[s]+f[t]**2);
    const p=[...pts].sort((a,b)=>a-b), init=[];
    if(p.at(-1)!==stop)throw Error("last boundary must be attained");
    for(let j=0;j<=3;j++){
        let number=0;
        for(let i=0;i+1<p.length;i++)
            if(f[6*j]<p[i] && p[i]<=f[6*j+6] && 100*p[i+1]>101*p[i])number++;
        init.push(number);
    }
    if(init.join()!=="6,31,46,45" || close.numberOfGaps!==54 || selected.numberOfGaps!==45)
        throw Error("unexpected count");
    return {strictRatio:"101/100",bufferRatio:"201/200",nearbyModelGaps:close.numberOfGaps,
        sharpModelGaps:selected.numberOfGaps,initialSectors:init,leastUniformSector:3,
        modelEndpointDistanceFromCellBoundaryGreaterThan:"1/400",
        modelAbsoluteDiscriminantGreaterThan:"1/2000",finiteShifts:p.length,maxFiniteShift:stop};
}

console.log(JSON.stringify(attest(spectrum),null,2));

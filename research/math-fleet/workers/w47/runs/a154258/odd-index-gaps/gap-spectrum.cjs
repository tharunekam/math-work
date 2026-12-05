// All comparisons use exact quadratic integers x+y*phi. Points are stored times 5.
function spectrum(N = 40, numer = 101, denom = 100, extended = false) {
    const add = (x,y) => [x[0]+y[0],x[1]+y[1]];
    const sub = (x,y) => [x[0]-y[0],x[1]-y[1]];
    const mul = ([a,b],[c,d]) => [a*c+b*d,a*d+b*c+b*d];
    const scl = ([a,b],c) => [a*BigInt(c),b*BigInt(c)];
    const conj = ([a,b]) => [a+b,-b];
    const sign = ([a,b]) => {
        const u=2n*a+b, pos=x=>x>0n?1:x<0n?-1:0;
        if(pos(u)===pos(b)||b===0n) return pos(u);
        if(u===0n) return pos(b);
        return u*u>5n*b*b ? pos(u):pos(b);
    };
    const cmp=(x,y)=>sign(sub(x,y));
    const phi=n=>{let r=[1n,0n], q=n<0?[-1n,1n]:[0n,1n]; for(let i=0;i<Math.abs(n);++i) r=mul(r,q);return r;};
    const F=a=>scl(phi(a),5), S=b=>mul(phi(2*b),[-1n,2n]);
    const zero=[0n,0n],one=F(0),top=F(6);
    const linear=[null,...Array.from({length:N+(extended?11:7)},(_,i)=>i-N)];
    const squared=[null,...Array.from({length:N+(extended?8:4)},(_,i)=>i-N)];
    const key=x=>x.join(','), distinct=new Map, railsA=[],railsB=[];
    for(const a of linear) for(const b of squared) {
        if(a!==null && b!==null && a%3===0 && b%3===0) continue;
        const z=add(a===null?zero:F(a),b===null?zero:S(b));
        if(a===null) railsB.push(z);
        if(b===null) railsA.push(z);
        if(!extended && (cmp(z,one)<0||cmp(z,top)>0)) continue;
        if(!distinct.has(key(z)))distinct.set(key(z),{z,expressions:[]});
        distinct.get(key(z)).expressions.push([a,b]);
    }
    const points=[...distinct.values()].sort((x,y)=>cmp(x.z,y.z));
    const tailA=F(-N-1),tailB=S(-N-1);
    if(cmp(add(tailA,tailB),one)>=0) throw Error("both-omitted corner reaches fundamental cell");
    function intersects(r,h,x,y){return cmp(r,y)<0 && cmp(add(r,h),x)>0;}
    const abs=x=>x<0n?-x:x;
    const gcd=(a,b)=>b===0n?abs(a):gcd(b,a%b);
    const ratio=(y,x)=>{
        let [u,v]=mul(y,conj(x)), d=mul(x,conj(x))[0];
        if(d<0n){u=-u;v=-v;d=-d;}
        const g=gcd(gcd(u,v),d);
        return [u/g,v/g,d/g];
    };
    if(extended) return {points,railsA,railsB,tailA,tailB,one,top,cmp,sub,add,scl};
    const records=[];
    for(let i=1;i<points.length;++i){
        const a=points[i-1],b=points[i];
        if(cmp(scl(b.z,denom),scl(a.z,numer))<=0)continue;
        if(railsB.some(r=>intersects(r,tailA,a.z,b.z))||railsA.some(r=>intersects(r,tailB,a.z,b.z)))throw Error("unresolved possible tail at "+a.z);
        let [x,y,d]=ratio(b.z,a.z);
        records.push({left:a.expressions,right:b.expressions,lo:a.z.map(String),hi:b.z.map(String),ratio:[x,y,d].map(String),decimal:(Number(x)+Number(y)*(1+Math.sqrt(5))/2)/Number(d)});
    }
    records.sort((a,b)=>{const [x,y,d]=a.ratio.map(BigInt),[u,v,e]=b.ratio.map(BigInt);return -cmp(scl([x,y],e),scl([u,v],d));});
    return {cutoff:N,strictThreshold:[numer,denom],finitePoints:points.length,numberOfGaps:records.length,gaps:records};
}

module.exports=spectrum;
if(require.main===module){
    const [cutoff=40,numerator=101,denominator=100]=process.argv.slice(2).map(Number);
    console.log(JSON.stringify(spectrum(cutoff,numerator,denominator),null,2));
}

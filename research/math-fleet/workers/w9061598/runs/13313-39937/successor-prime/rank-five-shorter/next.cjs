"use strict";
const fs = require("node:fs"), path = require("node:path");
const {collectRows} = require("./directed.cjs");
const wide = fs.readFileSync(path.join(__dirname, "../wide-fixed-rank-tail.cjs"), "utf8");
const strengthened = wide.replace("const rFloor=1n<<48n","const rFloor=1n<<50n").split("module.exports")[0];
const makeWide = Function(strengthened+"\nreturn makeWideTail")();

function possibleNext(row, entry, model, first = (1n<<50n)-1n, rFloor = 1n<<50n) {
    const n = row.map(BigInt), qFloor = first > (1n<<56n) ? first : 1n<<56n;
    let cut = (1n << BigInt(entry.cutPower))-1n, ub = BigInt(entry.upper);
    const lower = BigInt(entry.lower);
    if (entry.decision !== "forced" || ub >= lower) throw Error("invalid prior bound");
    if (cut >= 2n*13313n**6n-1n || cut >= 1n<<85n) throw Error("named search degree is insufficient");
    const stride = 39936n, residue = 13313n, fixed = [13313n,39937n,1238926361552897n,
         93461639715357977769163558199606896584051237541638188580280321n];
    let a = 4194304n, b = 4196191n, tips = [31n,223n,607n];
    for (const v of n) {
        a *= v+1n; b *= v;
        tips = [...tips.filter(p=>(v+1n)%p!==0n),v];
    }
    const raw = model.candidates(n, first, cut-1n);
    const numeric = raw.filter(v=>a*(v+1n)<b*v);
    let left=0, right=numeric.length;
    while (left<right) {
        const mid=Math.floor((left+right)/2), q=numeric[mid], u=model.bound(n,q).upper;
        if (u<lower) {right=mid;cut=q;ub=u;} else {left=mid+1;}
    }
    if (cut>qFloor) {
        let lo=qFloor, hi=cut;
        for (let t=0;t<14 && lo<hi;t++) {
            const m=(lo+hi)/2n, u=model.bound(n,m).upper;
            if (u<lower){cut=m;ub=u;hi=m;} else lo=m+1n;
        }
    }
    const maxJ = cut/(rFloor+1n), sampled = new Set();
    if (maxJ>=rFloor) throw Error("second variable-r factor possible");
    let odds=[1n];
    for (const f of fixed) {
        const initial=odds.slice();
        for (const v of initial) for(let t=v*f;t<=maxJ;t*=f) odds.push(t);
    }
    for (const tip of tips) {
        const initial=odds.slice(); for (const v of initial) if(v*tip<=maxJ)odds.push(v*tip);
    }
    for(const v of odds)for(let j=2n*v;j<=maxJ;j*=2n)sampled.add(j);
    const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;};
    const numerics=numeric.filter(q=>q<cut).map(String), forms=[];
    for(const j of [...sampled].sort((x,y)=>x<y?-1:x>y?1:0)){
        if(j%3n!==1n||gcd(j*residue-1n,stride)!==1n)continue;
        const smallest=(qFloor+j)/j, lo=smallest>rFloor?smallest:rFloor+1n, hi=cut/j;
        const firstK=(lo-residue+stride-1n)/stride, lastK=(hi-residue)/stride;
        if(firstK>lastK)continue;
        const r0=residue+stride*firstK,r1=residue+stride*lastK;
        if(r0<=rFloor||j*r0-1n<qFloor||j*r1-1n>=cut||r0<lo||r1>hi)throw Error("bad symbolic endpoint");
        forms.push({j:String(j),firstK:String(firstK),lastK:String(lastK)});
    }
    return {i:entry.i,cut:String(cut),upper:String(ub),lower:String(lower),
            rawNumeric:raw.length,named:numerics,forms};
}
module.exports={possibleNext};
if(require.main===module){
    const [len,from]=process.argv.slice(2).map(Number), rows=collectRows()[len],model=makeWide({rank:5,minRRoot:2**56});
    const file=path.join(__dirname,"length-"+len,"range-"+String(from).padStart(4,"0")+".json");
    const prior=JSON.parse(fs.readFileSync(file,"utf8"));
    const result=prior.results.filter(z=>z.decision==="forced").map(z=>possibleNext(rows[z.i],z,model));
    console.log(JSON.stringify({length:len,start:prior.start,stop:prior.stop,priorRowSha256:prior.rowSha256,records:result},null,2));
}

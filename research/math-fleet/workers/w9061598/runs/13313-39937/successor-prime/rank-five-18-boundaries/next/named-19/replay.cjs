"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const dir=__dirname, parent=path.resolve(dir,".."),boundary=path.resolve(dir,"../.."),root=path.resolve(dir,"../../..");
const {extended,seed}=require(path.join(root,"replay-rank-five-2p50.cjs"));
const wide=fs.readFileSync(path.join(root,"wide-fixed-rank-tail.cjs"),"utf8").split("module.exports")[0].replace("const rFloor=1n<<48n","const rFloor=1n<<52n");
const make=Function(wide+";return makeWideTail")();
function mulcert(row){const powers=[2n**3328n,13313n**64n,39937n**64n,1238926361552897n**8n,93461639715357977769163558199606896584051237541638188580280321n**2n,2n**104n];let a=4194304n,b=4196191n;for(const t of [...powers,...row.map(BigInt)]){a*=t+1n;b*=t}if(b<a)throw Error('nonpositive deficit');return (b-a)*10n**26n/b}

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

const read=p=>JSON.parse(fs.readFileSync(p,"utf8"));
const flat=(d,re)=>fs.readdirSync(d).filter(s=>re.test(s)).sort().flatMap(s=>{const v=read(path.join(d,s));return v.records||v.rows;});
const plan=flat(parent,/^range-\d+\.json$/).flatMap(([s,i,z])=>z.named.map(n=>[s,i,n])),out=flat(dir,/^rows-\d+\.json$/);assert.equal(plan.length,3012);assert.equal(out.length,plan.length);
const bank=new Map();
function load(key){if(key==="exact18model")return wide;if(key==="exact18Lower")return mulcert.toString();if(key==="r18Poss")return possibleNext.toString();if(key==="r18Late19")return plan;const id=Number(key.replace("rank5Eq18Seed",""));if(!bank.has(id))bank.set(id,extended.boundedExtension(seed.kept.slice(id,id+1),21,2**50-1).survivors.filter(z=>z.length===18));return bank.get(id);}
function store(key,value){const base=Number(key.replace("r18Cap19Rec",""));assert.deepEqual(value,out.slice(base,base+value.length));}
function classify19(start,end){const model=Function(load("exact18model")+";return makeWideTail")()({rank:5,minRRoot:2**56}),lower=Function("return "+load("exact18Lower"))(),poss=Function("return "+load("r18Poss"))(),plan=load("r18Late19"),seeds=new Map();const out=[];for(let h=start;h<end;h++){const [s,i,n]=plan[h];if(!seeds.has(s))seeds.set(s,load("rank5Eq18Seed"+s));let row=[...seeds.get(s)[i],n],l;try{l=lower(row)}catch(e){if(!String(e).includes("nonpositive deficit"))throw e;out.push([s,i,n,null,null,"no deficit"]);continue;}const first=BigInt(n)+1n;const budget=13n*10n**26n;const bounded={candidates:model.candidates,bound:(names,k)=>{const v=model.bound(names,k).upper,cap=(budget+k-1n)/k;return {upper:cap<v?cap:v}}};let y=bounded.bound(row,first).upper;if(y<l){out.push([s,i,n,String(l),String(y),"excluded"]);continue;}let pow=first.toString(2).length;for(;pow<=84;pow++){y=bounded.bound(row,(1n<<BigInt(pow))-1n).upper;if(y<l)break;}if(pow>84){out.push([s,i,n,String(l),String(y),"uncut"]);continue;}const witness=poss(row,{i:h,decision:"forced",cutPower:pow,upper:String(y),lower:String(l)},bounded,first,1n<<52n);out.push([s,i,n,String(l),String(y),"forced",pow,witness]);}store("r18Cap19Rec"+start,out);return out.length;}
for(let i=0;i<out.length;i+=50)classify19(i,Math.min(i+50,out.length));console.log("Replayed all",out.length,"late named-nineteenth cases.");

function fibers7(base,cert,samples,parity=0) {
    const rare=base.filter(([p,t])=>t%7===0),other=base.filter(([p,t])=>t%7!==0);
    const gcd=(a,b)=>b?gcd(b,a%b):a, L=other.reduce((s,[p,t])=>s/gcd(s,t)*t,6);
    const models=rare.map(([ps,T])=>{let p=BigInt(ps),a=0n,b=1n,f=[],q=[];
        for(let i=0;i<T;i++){f.push(a);q.push(a*a%p);[a,b]=[b,(a+b)%p];}return {p,T,f,q};});
    const cells=new Set(cert.cells.map(c=>c[0]*24+c[1]));let state=35117;
    function next(){state^=state<<13;state^=state>>>17;state^=state<<5;return state>>>0;}
    const pc=(v)=>{v-=v>>>1&0x55555555;v=(v&0x33333333)+(v>>>2&0x33333333);return ((v+(v>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
    function isCover(s,t){
        const choices=[];
        for(const {p,T,f,q} of models){
            const blocks=new Map();
            for(let a=0;a<7;a++)for(let b=0;b<7;b++){
                const i=a*7+b, z=(f[(s+L*a)%T]+q[(t+L*b)%T])%p;
                let v=blocks.get(z);if(!v){v=[0,0,0];blocks.set(z,v);}v[i<32?0:1]|=1<<(i%32);v[2]++;
            }
            const v=[...blocks.values()].filter(x=>x[2]>1).sort((a,b)=>b[2]-a[2]);
            if(v.length)choices.push(v);
        }
        choices.sort((a,b)=>b[0][2]-a[0][2] || a.length-b.length);
        let nodes=0;
        function tryIt(j,l,h,gain){
            nodes++;
            if(gain>=16)return true;
            let cap=gain;
            for(let k=j;k<choices.length;k++){
                let peak=1;for(const [a,b,n] of choices[k]){if(n<=peak)break;peak=Math.max(peak,pc(a&~l)+pc(b&~h));}
                cap+=peak-1;
            }
            if(cap<16)return false;
            const options=[];for(const [a,b] of choices[j]){
                const score=pc(a&~l)+pc(b&~h)-1;if(score>0)options.push([a,b,score]);}
            options.sort((a,b)=>b[2]-a[2]);
            for(const [a,b,k] of options)if(tryIt(j+1,l|a,h|b,gain+k))return true;
            return tryIt(j+1,l,h,gain);
        }
        const yes=tryIt(0,0,0,0);
        return [yes,nodes,choices.length,Math.max(...choices.map(v=>v[0][2]))];
    }
    const p=[];let good=0;
    for(let idx=0;idx<samples;){const s=next()+2,t=next()+2,a=Number(s%3!==0),b=Number(t%3!==0);
        if(!(a||b)||(a+b)%2===parity||parity===0&&!cells.has(s%24*24+t%24))continue;idx++;
        const r=isCover(s,t);if(!r[0])good++; p.push([s,t,...r]);}
    return {samples,good,largestNodes:Math.max(...p.map(x=>x[3])),record:p};
}
const fs=require('node:fs'),path=require('node:path');
const root=path.resolve(__dirname,'../../../..','period-upper'),read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const conditional=read(path.join(root,'600-0-conditioned.json')),cert=read(path.join(root,'600-0-restricted-certificate.json')),long=read(path.join(__dirname,'pisano-spectrum-six.json'));
const pool=new Map(conditional.core);for(const [p] of cert.deleted)pool.delete(p);
for(const e of long.periods)if(e.T>600)for(const p of e.primes)pool.set(p,e.T);
for(const p of ['59779','120074026624398979403194983601'])pool.set(p,486);
const data=[...pool].filter(([p,t])=>t%25&&t%243);
const r=fibers7(data,cert,Number(process.argv[2]||10000));
console.log(JSON.stringify({tested:r.samples,entirelyAvoidable:r.good,largestSearch:r.largestNodes}));

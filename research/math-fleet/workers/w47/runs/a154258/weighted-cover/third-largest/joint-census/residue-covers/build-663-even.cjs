const fs=require('node:fs');
const path=require('node:path');
const crypto=require('node:crypto');
const sha256=bytes=>crypto.createHash('sha256').update(bytes).digest('hex');
function build663(cert,cond,exc,parity){
    const M=new Map(cond.core);
    if(parity===0)for(const [p] of cert.deleted)M.delete(p);
    for(const r of exc.periods)if(r.T>600)for(const p of r.primes)M.set(p,r.T);
    for(const p of ["59779","120074026624398979403194983601"])M.set(p,486);
    if(M.size!==140)throw Error("bad core "+M.size);
    const gcd=(a,b)=>b===0?a:gcd(b,a%b),lcm=(a,b)=>a/gcd(a,b)*b;
    const all=[...M].map(([p,T])=>[BigInt(p),T]).sort((a,b)=>a[0]<b[0]?-1:a[0]>b[0]?1:0);
    const base=all.filter(([p,T])=>T%25!==0 && T%243!==0);
    const stride=base.reduce((q,r)=>lcm(q,r[1]),6);
    if(base.length!==108||stride!==1451520)throw Error("base "+base.length);
    function table([p,T]){
        let x=0n,y=1n;const f=[],sq=[];
        for(let i=0;i<T;i++){f.push(x);sq.push(x*x%p);[x,y]=[y,(x+y)%p];}
        if(x||y!==1n)throw Error("return");
        return {p,T,f,sq};
    }
    function section(item){
        const {p,T,f,sq}=table(item),g=gcd(T,stride),e=T/g, cache=new Map();
        return {e,max(s,t){const a=s%g,b=t%g,k=a*g+b;if(cache.has(k))return cache.get(k);
            const hits=new Map();let peak=0;
            for(let i=a;i<T;i+=g)for(let j=b;j<T;j+=g){const v=(f[i]+sq[j])%p,c=(hits.get(v)||0)+1;hits.set(v,c);if(c>peak)peak=c;}
            cache.set(k,peak);return peak;}};
    }
    const groups=[25,243].map(z=>all.filter(([p,T])=>T%z===0).map(section));
    if(groups[0].length!==20||groups[1].length!==12)throw Error("fibers");
    const cells=parity===0?new Set(cert.cells.map(c=>c[0]*24+c[1])):null;
    let x=35117;function next(){x^=x<<13;x^=x>>>17;x^=x<<5;return x>>>0;}
    const ss=[],tt=[],trace=[],chosen=[];let sampled=0,max=[0,0];
    while(ss.length<24576){
        let s=next()+2,t=next()+2;const u=Number(s%3!==0),v=Number(t%3!==0);
        if(!(u||v)||(u+v)%2===parity)continue;
        sampled++;
        if(cells&&!cells.has((s%24)*24+t%24))continue;
        let caps=[];
        for(let j=0;j<2;j++){let den=j===0?25:81;let weight=0;for(const q of groups[j])weight+=q.max(s,t)*den/(q.e*q.e);if(weight>=den)break;caps.push(weight);}
        if(caps.length<2)continue;
        ss.push(s);tt.push(t);trace.push([s,t,...caps].join("\t")+"\n");chosen.push([sampled-1,...caps]);
        for(let j=0;j<2;j++)max[j]=Math.max(max[j],caps[j]);
    }
    const n=ss.length,k=base.length,bytes=new Uint8Array(8+k*(4+2*n)),view=new DataView(bytes.buffer);let pos=0;
    const u32=(v)=>{view.setUint32(pos,v,true);pos+=4;};u32(n);u32(k);const cols=[];
    for(const item of base){
        const {p,T,f,sq}=table(item), raw=ss.map((s,i)=>(f[s%T]+sq[tt[i]%T])%p);
        const vals=[...new Set(raw)].sort((a,b)=>a<b?-1:a>b?1:0);const map=new Map(vals.map((v,i)=>[v,i]));
        u32(vals.length);const col=Uint16Array.from(raw.map(x=>map.get(x)));for(const label of col){view.setUint16(pos,label,true);pos+=2;}
        cols.push([vals.length,Buffer.from(col.buffer).toString('base64')]);
    }
    const tr=trace.join(""),traceHash=sha256(Uint8Array.from(tr,c=>c.charCodeAt(0)));
    const metadata={parity,rows:n,columns:k,stride,lastRank:sampled,maxCaps:max,traceHash,matrixHash:sha256(bytes)};
    return {cols,chosen,metadata};
}

const source=path.resolve(__dirname,'../../../..','period-upper');
const read=p=>JSON.parse(fs.readFileSync(p,'utf8'));
const result=build663(read(path.join(source,'600-0-restricted-certificate.json')),
    read(path.join(source,'600-0-conditioned.json')),read(path.join(__dirname,'pisano-spectrum-six.json')),0);
const want='13f08280131438714ed49119505e7faf677817d4f3d803ec291be725b27efa19';
if(result.metadata.matrixHash!==want||result.metadata.traceHash!=='b9c403ca635cd864be72589dd856f393ee5fa2129f39d46915a25c28bc3e7eae')throw Error('independent hash mismatch');
console.log(JSON.stringify(result.metadata));
if(process.argv[2]){
    const parts=[], header=Buffer.alloc(8);
    header.writeUInt32LE(result.metadata.rows,0);header.writeUInt32LE(result.cols.length,4);parts.push(header);
    for(const [width,bytes] of result.cols){
        const w=Buffer.alloc(4);w.writeUInt32LE(width);parts.push(w,Buffer.from(bytes,'base64'));
    }
    fs.writeFileSync(process.argv[2],Buffer.concat(parts));
}

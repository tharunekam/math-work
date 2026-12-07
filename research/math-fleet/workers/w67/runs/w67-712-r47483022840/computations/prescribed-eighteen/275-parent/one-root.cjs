function regOne(words,tsv,rows){
 const tri=[],pc=new Uint8Array(32768);for(let a=0;a<15;a++)for(let b=a+1;b<15;b++)for(let c=b+1;c<15;c++)tri.push(1<<a|1<<b|1<<c);for(let i=1;i<32768;i++)pc[i]=pc[i>>1]+(i&1);
 const flags=tsv.trimEnd().split('\n').map(x=>x.split('\t')).filter(x=>x[7]);
 let totals={flags:flags.length,layouts:0,noCrossHole:0,ddPossible:0,oldUVDegree:0,yyPossible:0},hits=[];
 const data=words.map(w=>{const G=tri.filter((_,i)=>w[i]==='1'),L=Array.from({length:15},()=>new Uint16Array(15));for(const t of G)for(let m=t;m;m&=m-1){const a=m&-m,b=(t^a)&-(t^a),c=t^a^b;L[31-Math.clz32(a)][31-Math.clz32(b)]|=c;L[31-Math.clz32(a)][31-Math.clz32(c)]|=b;}return L;});
 for(const x of flags){const o=+x[0],v=+x[1],T=+x[2],h=+x[3],L=data[o],W=32767^1<<v,H=[];for(let ii=T;ii;ii&=ii-1){let i=ii&-ii;for(let jj=(ii^i)&L[v][31-Math.clz32(i)];jj;jj&=jj-1)H.push(i|(jj&-jj));}if(H.length!==h)throw Error('holes');
 const fs=rows.filter(r=>r[4]===1&&r[7]===22&&r[3]===h&&r[6]===275).map(r=>r[2]);
 for(let S=W;S;S=(S-1)&W){if(pc[S]!==8)continue;totals.layouts++;let Y=W^S,J=S&~T;if(H.some(e=>(e&S)&&(e&Y)))continue;totals.noCrossHole++;
 const HD=H.filter(e=>(e&S)===e);if(HD.some(e=>L[31-Math.clz32(e&-e)][31-Math.clz32(e^(e&-e))]&Y))continue;totals.ddPossible++;
 let avoid=0;for(let m=J;m;m&=m-1)avoid|=L[v][31-Math.clz32(m&-m)];const maxX=pc[J]+pc[Y&~avoid],minX=pc[J];let viable=fs.filter(f=>f>=minX&&f<=maxX);if(!viable.length)continue;totals.oldUVDegree++;
 let allowedY=0;for(let ii=Y;ii;ii&=ii-1){const i=ii&-ii;for(let jj=ii^i;jj;jj&=jj-1)if(!(L[31-Math.clz32(i)][31-Math.clz32(jj&-jj)]&S))allowedY++;}
 for(const f of viable){const need=11-f-HD.length;if(need<0||need>allowedY)continue;totals.yyPossible++;hits.push([o,v,T,h,S,f,need,maxX,allowedY]);}
 }}return {totals,hits};
}
const fs=require('node:fs'),path=require('node:path');
const words=fs.readFileSync(path.join(__dirname,'ordinary275.txt'),'utf8').trim().split(/\s+/);
const flags=fs.readFileSync(path.join(__dirname,'../../prescribed-seventeen/mark14-equality/flags-275.tsv'),'utf8');
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'one-root-rows.json'),'utf8'));
const r=regOne(words,flags,rows);if(r.totals.flags!==645||r.totals.layouts!==1936935||r.hits.length)throw Error('single root screen');console.log(JSON.stringify(r.totals));

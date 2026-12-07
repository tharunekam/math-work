"use strict";
function gcd(a,b){a=a<0n?-a:a; b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
const cmp=(a,b)=>a<b?-1:a>b?1:0;
function perm(n){let a=[[]];for(let j=0;j<n;j++)a=a.flatMap(v=>Array.from({length:v.length+1},(_,k)=>[...v.slice(0,k),j,...v.slice(k)]));return a}
const perms=perm(3), four=perm(4);
function seeds(H){
 const byCube=new Map(),seen=new Map();
 for(let k=-H;k<=H;k++) if(k)byCube.set(k**3,k);
 for(let a=-H;a<0;a++)for(let b=a;b<=H;b++){if(!b||b===-a)continue;const s=a**3+b**3;
 for(let c=b;c<=H;c++){if(!c||c===-b||c===-a)continue;const d=byCube.get(-s-c**3);
 if(d===undefined||d<c||d===-a||d===-b||d===-c)continue;
 const pos=[a,b,c,d],neg=pos.slice().reverse().map(k=>-k);
 const key=pos.join(",")<neg.join(",")?pos:neg;
 if(seen.has(key.join(",")))continue;
 const z=key.map(BigInt);if(z.reduce(gcd)!==1n)continue;seen.set(key.join(","),z)
 }}return [...seen.values()];
}
function point(v,seen){
 const neg=v.filter(a=>a<0n);if(neg.length!==1&&neg.length!==3||v.includes(0n))return false;
 if(neg.length===3)v=v.map(z=>-z);
 const h=-v.find(z=>z<0n),s=v.filter(z=>z>0n).sort(cmp);
 if(s[0]===s[1]||s[1]===s[2])return false;
 const g=v.reduce(gcd);const row=[...s,h].map(z=>z/g);
 const key=row.join(",");if(!seen.has(key))seen.set(key,row);
 return true;
}
function generate(H=200,K=100,L=11){
 const u=seeds(H),v=seeds(K),m=new Map();
 const metrics={seedChord:u.length,seedTangent:v.length,attempts:0,proper:0,positiveChords:0,
 tangentAttempts:0,positiveTangents:0};const pp=u.map(q=>four.map(k=>k.map(i=>q[i])));
 for(let i=0;i<u.length;i++){const p=u[i],p2=p.map(z=>z*z);
 for(let j=i;j<u.length;j++)for(const q of pp[j]){
 metrics.attempts++;let a=0n,b=0n;for(let k=0;k<4;k++){a+=p2[k]*q[k];b+=p[k]*q[k]*q[k]}
 if(!a||!b)continue;metrics.proper++;
 if(point(p.map((z,k)=>b*z-a*q[k]),m))metrics.positiveChords++;
 }}
 const chordRows=m.size;const tan=new Map();const slopes=[[1n,0n]];
 for(let n=1;n<=L;n++)for(let k=-L;k<=L;k++)if(gcd(BigInt(k),BigInt(n))===1n)slopes.push([BigInt(k),BigInt(n)]);
 for(const p of v)for(let o=0;o<4;o++)for(let t=0;t<4;t++){if(t===o)continue;
 const [i,j]=[0,1,2,3].filter(w=>w!==t&&w!==o),pt=p[t]**2n,pi=p[i]**2n,pj=p[j]**2n,
 gi=gcd(pt,pi),gj=gcd(pt,pj);
 for(const [a,b] of slopes){metrics.tangentAttempts++;const w=[0n,0n,0n,0n];
 w[i]=a*(pt/gi);w[j]=b*(pt/gj);w[t]=-a*(pi/gi)-b*(pj/gj);
 let c=0n,d=0n;for(let k=0;k<4;k++){c+=w[k]**3n;d+=3n*p[k]*w[k]**2n}
 if(!c||!d)continue;
 if(point(p.map((z,k)=>c*z-d*w[k]),tan))metrics.positiveTangents++;
 }}
 const overlap=[...tan.keys()].filter(k=>m.has(k)).length;for(const [k,row] of tan)m.set(k,row);
 const rows=[...m.values()].sort((a,b)=>cmp(a[3],b[3])||cmp(a[0],b[0])||cmp(a[1],b[1])||cmp(a[2],b[2]));
 for(const [a,b,c,d] of rows)if(a**3n+b**3n+c**3n!==d**3n||gcd(gcd(a,b),gcd(c,d))!==1n)throw Error("bad row");
 return {rows,metrics:{...metrics,chordRows,tangentRows:tan.size,overlap,union:rows.length,maxDenominator:String(rows.at(-1)[3])}};
}
function hashAscii(s){
 const primes=[];for(let v=2;primes.length<64;v++)if(primes.every(p=>v%p!==0))primes.push(v);
 const frac=v=>Math.floor(2**32*(v%1))>>>0,rot=(v,r)=>(v>>>r)|(v<<(32-r));
 const H=primes.slice(0,8).map(v=>frac(Math.sqrt(v))),K=primes.map(v=>frac(Math.cbrt(v)));
 const n=s.length,total=Math.ceil((n+9)/64)*64,len=n*8,w=new Uint32Array(64);
 function byte(i){if(i<n)return s.charCodeAt(i);if(i===n)return 128;if(i<total-8)return 0;return Math.floor(len/2**(8*(total-i-1)))&255}
 for(let i=0;i<total;i+=64){for(let j=0;j<16;j++){const k=i+4*j;w[j]=byte(k)*16777216+byte(k+1)*65536+byte(k+2)*256+byte(k+3)}
 for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=w[j-16]+(rot(x,7)^rot(x,18)^x>>>3)+w[j-7]+(rot(y,17)^rot(y,19)^y>>>10)}
 let [a,b,c,d,e,f,g,h]=H;for(let j=0;j<64;j++){const z=h+(rot(e,6)^rot(e,11)^rot(e,25))+((e&f)^(~e&g))+K[j]+w[j],k=(rot(a,2)^rot(a,13)^rot(a,22))+((a&b)^(a&c)^(b&c));h=g;g=f;f=e;e=(d+z)>>>0;d=c;c=b;b=a;a=(z+k)>>>0}
 for(let j=0;j<8;j++)H[j]=(H[j]+[a,b,c,d,e,f,g,h][j])>>>0}
 return H.map(v=>v.toString(16).padStart(8,"0")).join("");
}
function field(p) {
 const cube=Array.from({length:p},(_,a)=>a**3%p),inv=Array(p).fill(0);
 for(let a=1;a<p;a++){let k=1;while(a*k%p!==1)k++;inv[a]=k}
 const s=[...new Set(cube)].sort((a,b)=>a-b),sc=new Uint8Array(p);s.forEach(a=>sc[a]=1);
 const signatures=[],ids=new Int32Array(p*p);ids.fill(-1);
 for(const a of s)for(const b of s){const c=(1-a-b+2*p)%p;if(!sc[c])continue;ids[a*p+b]=signatures.length;signatures.push([a,b,c])}
 const wild=signatures.length,sw=signatures.concat([[p,p,p]]);
 const pairOK=Array.from({length:p+1},(_,u)=>Uint8Array.from({length:p+1},(_,v)=>u===p||v===p||sc[(1-u-v+2*p)%p]?1:0));
 function signature(row){const d=Number(row[3]%BigInt(p));if(d===0)return wild;
 const vals=row.slice(0,2).map(a=>cube[Number(a%BigInt(p))*inv[d]%p]);
 const id=ids[vals[0]*p+vals[1]];if(id<0)throw Error("invalid signature");return id;}
 const relative=sw.map((v,i)=>perms.map(pr=>i===wild?wild:ids[v[pr[0]]*p+v[pr[1]]]));
 function compatible(a,b){const x=sw[a],y=sw[b];return pairOK[x[0]][y[0]]&&pairOK[x[1]][y[1]]&&pairOK[x[2]][y[2]]}
 return {p,s,ids,sw,wild,pairOK,signature,relative,compatible};
}
function cubeRoot(n){if(n<=0n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y}}
function exact(a,b,perm,partial=false){
 const A=a.slice(0,3).map(x=>x*b[3]),B=perm.map(i=>b[i]*a[3]),d=a[3]*b[3],z=[];
 for(let i=0;i<3;i++){const n=d**3n-A[i]**3n-B[i]**3n;if(n<=0n)return null;const r=cubeRoot(n);if(r**3n!==n)return null;z.push(r)}
 if(z.reduce((s,v)=>s+v**3n,0n)!==d**3n)throw Error("third row failed");
 return {distinct:new Set([...A,...B,...z]).size,rows:[A,B,z].map(r=>r.map(String)),height:String(d)};
}
function makeIndex(rows,options={}) {
 const {primary=193,second=[43,61,67,73,79,97],tail=[103,109,127,139,151,157,163,181,199,211,223,229]}=options;
 const main=field(primary),group=Array.from({length:main.wild+1},()=>[]);
 for(const r of rows)group[main.signature(r)].push(r);
 const byMain=group.map((_,a)=>group.map((_,b)=>b).filter(b=>group[b].length&&main.compatible(a,b)));
 const ordered=[],pos=[],begin=[],end=[],info=[];
 for(let k=0;k<group.length;k++){while(ordered.length%32)ordered.push(null);begin.push(ordered.length/32);
 for(const r of group[k]){pos.push(ordered.length);info.push(k);ordered.push(r)}
 end.push(Math.ceil(ordered.length/32))}
 while(ordered.length%32)ordered.push(null);
 const nW=ordered.length/32,F=[...second,...tail].map(field);
 const codes=F.map(f=>{const a=new Uint16Array(ordered.length);for(const i of pos)a[i]=f.signature(ordered[i]);return a});
 const tables=[];
 for(let pi=0;pi<second.length;pi++){
 const f=F[pi],bins=Array.from({length:3},()=>Array.from({length:f.p+1},()=>null));
 for(let j=0;j<3;j++)for(const u of [...f.s,f.p]){const bits=new Uint32Array(nW);bins[j][u]=bits;
 for(const i of pos)if(f.pairOK[u][f.sw[codes[pi][i]][j]])bits[i>>5]|=1<<(i%32);}
 tables.push(f.sw.map(([a,b,c])=>{const out=new Uint32Array(nW),u=bins[0][a],v=bins[1][b],w=bins[2][c];
 for(let i=0;i<nW;i++)out[i]=u[i]&v[i]&w[i];return out}));
 }
 function search(lo,hi){
 const cc={anchors:0,words:0,secondarySurvivors:0,allModuliSurvivors:0,full:0,nine:0},hits=[];
 for(let h=lo;h<Math.min(hi,pos.length);h++){
 const i=pos[h],a=ordered[i],primeCode=info[h],aW=i>>>5;
 for(let k=0;k<6;k++){const pr=perms[k],ac=F.map((f,z)=>f.relative[codes[z][i]][k]);
 const masks=tables.map((t,z)=>t[ac[z]]);
 const [s0,s1,s2,s3,s4,s5]=masks;
 for(const b of byMain[main.relative[primeCode][k]]){const l=Math.max(begin[b],aW),r=end[b];if(l>=r)continue;
 cc.words+=r-l;
 for(let w=l;w<r;w++){let bits=s0[w]&s1[w]&s2[w]&s3[w]&s4[w]&s5[w];
 if(w===aW)bits=(i%32===31)?0:bits&(-1<<((i%32)+1));
 while(bits){const low=bits&-bits,j=(w<<5)+31-Math.clz32(low);bits^=low;cc.secondarySurvivors++;
 let bad=false;for(let t=second.length;t<F.length;t++){if(!F[t].compatible(ac[t],codes[t][j])){bad=true;break}}
 if(bad)continue;cc.allModuliSurvivors++;
 const result=exact(pr.map(u=>a[u]).concat(a[3]),ordered[j],[0,1,2]);if(!result)continue;cc.full++;if(result.distinct===9){cc.nine++;hits.push(result)}
 }
 }}
 }cc.anchors++;
 }
 return {lo,hi:Math.min(hi,pos.length),counts:cc,hits};
 }
 return {search,parameters:{primary,second,tail,slots:ordered.length,rows:pos.length}};
}
if(require.main===module){const raw=process.argv.slice(2).map(Number),g=generate(),csv=g.rows.map(r=>r.join(",")).join("\n")+"\n";
 const index=makeIndex(g.rows);const lo=raw[0]??0,hi=raw[1]??g.rows.length,step=raw[2]??16384;
 console.log(JSON.stringify({generation:g.metrics,sha256:hashAscii(csv),bytes:csv.length,index:index.parameters}));
 for(let i=lo;i<hi;i+=step)console.log(JSON.stringify(index.search(i,Math.min(i+step,hi))));
}
module.exports={generate,makeIndex,exact,hashAscii};

// Rebuild the D393=1865 native-carrier signed incidence census.
// Usage from a complete pinned W102 checkout: node enumerate-d393.mjs result.json
import {execFileSync} from 'node:child_process';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {writeFileSync} from 'node:fs';
const D="research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native",P="research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323";
function read(ref,path){return JSON.parse(execFileSync('git',['show',ref+':'+path],{maxBuffer:16*1024*1024}));}
function sha(b){return createHash('sha256').update(b).digest('hex');}
function inflate(s,n){const a=Uint8Array.from(inflateSync(Buffer.from(s,'base64')));if(a.length!==n)throw Error('input size');return a;}
function unpack(s){let start=0,k=0,p=1,z=[];for(let b of Buffer.from(s,'base64')){k+=(b&127)*p;if(b<128){start+=k;z.push(start);k=0;p=1;}else p*=128;}if(p!==1)throw Error('ULEB128');return z;}
function nativeLedger(inf,j){const b=inf(j.grouped_zlib_base64,j.grouped_bytes),d=new DataView(b.buffer);let p=0;const u=()=>b[p++],h=()=>{let v=d.getUint16(p,true);p+=2;return v;},w=()=>{let v=d.getUint32(p,true);p+=4;return v;};let neg=new Uint16Array(2187);for(let i=1;i<2187;i++)neg[i]=(3-i%3)%3+3*neg[i/3|0];let groups=[];for(let s=0;s<36;s++){if(u()!==s)throw Error('support');let ng=h(),rows=[];for(let k=0;k<ng;k++){let axes=Array.from({length:13},h),nr=h();for(let i=0;i<nr;i++){let id=h(),v=[0,...Array.from({length:3},()=>{let x=u();return (x&16?neg[axes[x&15]]:axes[x&15]);})],mask=w();let signs=axes.map((a,i)=>[a,v[(mask>>>(2*i))&3]]);let cells=[];for(let t of v.slice(1)){let a=Math.min(...signs.filter(q=>q[1]===t).map(q=>q[0]));cells.push(a*2187+t);}for(let [a,t] of signs)if(!t)cells.push(2187*a);if(cells.length!==7)throw Error('row width');rows.push({s,id,signs,cells});}}rows.sort((a,b)=>a.id-b.id);if(rows.length!==j.support_counts[s])throw Error('wrong population');groups.push(rows);}if(p!==b.length)throw Error('input suffix');return groups;}



function maskNew(u,keys,sha){let n=2187,neg=new Uint16Array(n);for(let i=1;i<n;i++)neg[i]=3*neg[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let k=0;for(let p=1;p<n;p*=3){k+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return k;};for(let k of keys){let t=k%n,d=(k-t)/n;for(let x of new Set([d,Math.min(add(d,t),neg[add(d,t)]),Math.min(add(d,neg[t]),neg[add(d,neg[t])])])){let i=x*n+t;u[i>>3]|=1<<(i%8);}}let count=0;for(let b of u)for(;b;b&=b-1)count++;return[count,sha(u)];}


function projectFixedHosts(g,baseFlags,companions,absolute,limit=3481,withOutput=false){
 const N=2187,NN=N*N,add=new Uint16Array(NN),ng=new Uint16Array(N);for(let x=1;x<N;x++)ng[x]=3*ng[x/3|0]+(3-x%3)%3;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++)add[x*N+y]=3*add[(x/3|0)*N+(y/3|0)]+(x+y)%3;
 const rep=x=>Math.min(x,ng[x]),sum=(x,y)=>add[x*N+y],dif=(x,y)=>sum(x,ng[y]),root=861356;
 const family=(d,t)=>{let a=rep(sum(d,t)),b=rep(dif(d,t));return Math.min(d,a,b)*N+t;},wanted=new Uint8Array(NN),keys=companions,ix=new Int32Array(NN).fill(-1);keys.forEach((k,j)=>{if(!(absolute[k>>3]&(1<<(k%8)))){wanted[k]=1;ix[k]=j;}});
 const fam=new Int32Array(NN).fill(-1);for(let d=1;d<N;d++)if(d===rep(d))for(let t=0;t<N;t++){let k=family(d,t);if(wanted[k])fam[d*N+t]=ix[k];}
 const signed=new Map([[1,0]]);for(let mark of g){let rootKey=mark[0].cells.find(k=>mark.every(r=>r.cells.includes(k))),t=rootKey%N,d=(rootKey-t)/N;for(let a of [d,rep(sum(d,t)),rep(dif(d,t))])signed.set(a,t);}if(signed.size!==109)throw Error('original signed laws');
 let donors=g[7].filter(r=>r.cells.includes(root)).map(r=>r.id);if(donors.join()!=='1351,1352,2971')throw Error('carrier split');
 let result=[];for(let row of g[7].filter(r=>r.id===1352||r.id===2971)){
 const table=new Map(signed);for(let [d,t]of row.signs){if(table.has(d)&&table.get(d)!==t)throw Error('fixed host incompatible');table.set(d,t);}let dirs=[...table],first=new Int32Array(keys.length).fill(-1),pairX=new Uint16Array(keys.length),pairY=new Uint16Array(keys.length),lastZ=new Uint16Array(keys.length),exteriorAdded=0,interiorAdded=0,tests=0,newlyCovered=0,actualChecks=0,conflict=null;
 for(let f=0;f<limit;f++){let off=N*f,par=new Uint16Array(N),size=new Uint16Array(N),tail=new Uint16Array(N),nx=new Int16Array(N).fill(-1),flag=baseFlags.slice(off,off+N),queue=[];for(let p=0;p<N;p++){par[p]=tail[p]=p;size[p]=1;if(flag[p]===1)queue.push(p);}
 const find=p=>{while(par[p]!==p){par[p]=par[par[p]];p=par[p];}return p;};
 let join=(u,v)=>{let a=find(u),b=find(v);if(a===b)return true;if(flag[a]&&flag[b]&&flag[a]!==flag[b])return false;if(flag[a]===1&&!flag[b]){for(let p=b;p>=0;p=nx[p])queue.push(p);}else if(flag[b]===1&&!flag[a]){for(let p=a;p>=0;p=nx[p])queue.push(p);}if(size[a]<size[b]){let z=a;a=b;b=z;}par[b]=a;size[a]+=size[b];flag[a]|=flag[b];nx[tail[a]]=b;tail[a]=tail[b];return true;};
 let initial=queue.length;
 outer:for(let j=0;j<queue.length;j++){let a=queue[j];for(let [d,t]of dirs){let b=sum(a,d),c=sum(a,sum(t,ng[d]));if(!join(b,c)){conflict=[f,a,d,t,b,c];break outer;}b=dif(a,d);c=sum(a,sum(t,d));if(!join(b,c)){conflict=[f,a,d,t,b,c];break outer;}}}
 if(conflict)break;let pos=[],ext=[];for(let x=0;x<N;x++){let s=flag[find(x)];if(s===1)pos.push(x);if(s===2){ext.push(x);if(baseFlags[off+x]!==2)exteriorAdded++;}}
 interiorAdded+=pos.length-initial;if(pos.length!==queue.length||pos.length>27){conflict=[f,'capacity',pos.length,queue.length];break;}
 for(let i=1;i<pos.length;i++)for(let j=0;j<i;j++){let x=pos[i],y=pos[j],d=rep(dif(x,y)),v=sum(x,y);if(table.has(d))continue;let keyBase=d*N,offset=v*N;for(let z of ext){let t=add[offset+z],index=fam[keyBase+t];tests++;if(index>=0){actualChecks++;if(first[index]===-1){first[index]=f;pairX[index]=x;pairY[index]=y;lastZ[index]=z;newlyCovered++;}}}}
 }
 result.push({id:row.id,limit,additional_interiors:interiorAdded,additional_exteriors:exteriorAdded,raw_signed_tests:tests,companion_hits:actualChecks,distinct:newlyCovered,conflict,certified:withOutput?keys.flatMap((k,j)=>first[j]>=0?[[k,first[j],pairX[j],pairY[j],lastZ[j]]]:[]):[]});
 }
 return result;
}
function basicFilter(g,keys,removed,root=861356){const N=2187,ng=new Uint16Array(N);for(let i=1;i<N;i++)ng[i]=3*ng[i/3|0]+(3-i%3)%3;const add=(x,y)=>{let u=0;for(let p=1;p<N;p*=3){u+=p*((x+y)%3);x=x/3|0;y=y/3|0;}return u;},rep=x=>Math.min(x,ng[x]),geo=k=>{let t=k%N,d=(k-t)/N;return {d,t,arms:t?[d,rep(add(d,t)),rep(add(d,ng[t]))]:[d],hole:rep(t)};},live=g.map(G=>G.filter(r=>!removed.has(8192*r.s+r.id))),marks=g.map(G=>G[0].cells.find(k=>G.every(r=>r.cells.includes(k)))),fixed=new Map([[1,0]]),nativeAx=new Set,holes=new Map;for(let k of marks){let m=geo(k);for(let d of m.arms)fixed.set(d,m.t);for(let d of [...m.arms,m.hole])nativeAx.add(d);holes.set(m.hole,k);}let postings=new Map;for(let r of live.flat())for(let k of r.cells)if(k%N&&!marks.includes(k)){if(!postings.has(k))postings.set(k,[]);postings.get(k).push(r);}let roots=postings.get(root),world=roots.map(r=>{let tab=new Map(r.signs),zeros=[1,...r.signs.filter(x=>!x[1]).map(x=>x[0])],sec=new Set;for(let i=0;i<zeros.length;i++)for(let j=0;j<i;j++)for(let z of [add(zeros[i],zeros[j]),add(zeros[i],ng[zeros[j]])])sec.add(rep(z));return{r,tab,sec,zeros};});
 function meet(r,p){if(r===p)return true;if(r.s===p.s)return false;let C=r.signs.filter(([d])=>p.signs.some(([e])=>d===e));if(C.length>1||C.some(([d,t])=>t||p.signs.find(x=>x[0]===d)[1]))return false;let z=[...new Set([1,...r.signs.filter(x=>!x[1]).map(x=>x[0]),...p.signs.filter(x=>!x[1]).map(x=>x[0])])],S=new Set(z);for(let i=1;i<z.length;i++)for(let j=0;j<i;j++){if(S.has(rep(add(z[i],z[j])))||S.has(rep(add(z[i],ng[z[j]]))))return false;}return true;}
 let good=[],counts={},pairMemo=new Map;function deny(k){counts[k]=1+(counts[k]||0);}
 for(let k of keys){if(k===root||marks.includes(k)||k===N){deny('fixed');continue;}let m=geo(k);if(m.arms.some(a=>!a||fixed.has(a)&&fixed.get(a)!==m.t)||m.t&&(!m.hole||m.hole===1||holes.has(m.hole)&&holes.get(m.hole)!==k)||!m.t&&holes.has(m.d)){deny('original signed geometry');continue;}let native=m.t&&[...m.arms,m.hole].some(a=>nativeAx.has(a));if(native&&!postings.has(k)){deny('no original carrier');continue;}let candidates=[];for(let w of world){if(m.t?([...m.arms,m.hole].some(x=>w.tab.has(x))&&!w.r.cells.includes(k)):(w.tab.has(m.d)&&w.tab.get(m.d)!==0||w.sec.has(m.d)))continue;if(native){let found=postings.get(k).find(p=>{let key=w.r.id*400000+p.s*8192+p.id;if(!pairMemo.has(key))pairMemo.set(key,meet(w.r,p));return pairMemo.get(key);});if(!found)continue;candidates.push([w.r.id,found.s,found.id]);}else candidates.push([w.r.id]);}
 if(!candidates.length)deny('incompatible with all three donors');else good.push([k,candidates]);}
 return{accepted:good,excluded:counts};}
const pack=read('29404cd6ed5e1e34980068ddb9c6af26f12ac82e',D+'/native-59984-physical.json');
const prior=read('ccd7b49f4d78f60e9d5cfccf34991914269bb360',D+'/native-59959-horn.json');
const more=read('cd89ef6216ab598dcabeb298ff5f6ba5c3f89822',D+'/carrier-655-634/absolute-654453.json');
const dead=new Set(prior.rows.map(r=>8192*r.native[0]+r.native[1]).concat([19*8192+2815,19*8192+4225]));
const g=nativeLedger(inflate,pack).map(G=>G.filter(r=>!dead.has(8192*r.s+r.id)));
const flags=new Uint8Array(2187*3481);
for(let start of [0,1150,2300,3450]){let o=read('fa5b33f83da7cd8250a84dfb9d9b076b8d3c960b',P+'/short-domain/bare-physical-flags-'+start+'.json');flags.set(inflate(o.flags_zlib_base64,o.planes*2187),start*2187);}
if(sha(flags)!=='ddfde96174fd844060fd17ecaf6ca6568b9792c161be92d8a304ef8cc99071c0')throw Error('physical cube');
const abs=read('be5e5021da4034a7a167e0ed5b0e0e53bcedba41',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/nonvector-plane-1/bare-after-39/ambient-mining/signed-pencil-41/conditional-membership/translated-work/deeper-equations/native/ambient-clauses/all-fragments/three-join-frontier/pair-saturation/native19-427/ambient-all-fragments/translated-singletons/absolute-654441.json");
const bits=inflate(abs.bitmask_zlib_base64,abs.uncompressed_bytes);
if(maskNew(bits,more.lost.map(r=>r[0]),sha)[1]!==more.sha256)throw Error('global signed mask');
const d33=read('e7609ceb943e6a0dd09dfa852ed470f15b2de339',"research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/aperiodic-optional/class-expansion/primary1660-support24/fourth/pair19-24/next-required/singleton-closure-1660/conditional-only-versus-654441.json");
const choices=unpack(d33.conditional_only_companions);
const projections=projectFixedHosts(g,flags,choices,bits,3481,true);
const found=new Set(projections[0].certified.map(r=>r[0]));
const overlap=projections[1].certified.filter(r=>found.has(r[0])).map(r=>r[0]);
const result=basicFilter(g,overlap,new Set(more.deaths.map(r=>8192*r[0]+r[1])));
if(result.accepted.length!==30401)throw Error('checked case count');
const good=new Set(result.accepted.map(r=>r[0]));
const output={eligible:result.accepted,filtered:result.excluded,physical:projections.map(p=>({...p,certified:p.certified.filter(r=>good.has(r[0]))}))};
if(!process.argv[2])throw Error('supply the output JSON path');
writeFileSync(process.argv[2],JSON.stringify(output)+'\n');
console.log(JSON.stringify({donors:projections.map(p=>[p.id,p.additional_interiors,p.additional_exteriors]),companions:result.accepted.length}));

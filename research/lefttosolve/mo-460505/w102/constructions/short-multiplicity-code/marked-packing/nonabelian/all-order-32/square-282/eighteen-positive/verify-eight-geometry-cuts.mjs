import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const root=path.dirname(fileURLToPath(import.meta.url));
function archive(stem){
 const meta=JSON.parse(fs.readFileSync(path.join(root,stem+'.json'),'utf8'));
 const payload=execFileSync('xz',['-dc'],{input:Buffer.from(fs.readFileSync(path.join(root,stem+'.xz.b64'),'utf8'),'base64'),maxBuffer:16*1024*1024});
 let i=0,bag={};for(const row of meta){const b=payload.subarray(i,i+row.bytes);i+=b.length;
  if(b.length!==row.bytes||crypto.createHash('sha256').update(b).digest('hex')!==row.sha256)throw Error('corrupt input '+row.path);
  bag[row.path]=b.toString('utf8');}
 if(i!==payload.length)throw Error('archive suffix');return bag;
}
const eight=archive('eight-results'),initial=archive('heavy-results');
const parse=x=>x.trim().split('\n').map(s=>s.split(' ').map(Number));
const models=parse(eight['twelve-pair-sections.tsv']),domains=parse(eight['twelve-pivot-domains.tsv']),layouts=JSON.parse(initial['signed-subsystems.json']);
const old=initial['completed-heavy-duals.jsonl'].trim().split('\n').map(JSON.parse);
function source(index){let t=domains[index],m=models[t[0]],X=m.slice(2,20),Q=[...layouts[t[1]].blocks.map(q=>q.map(i=>X[i])),m.slice(20,24),m.slice(24,28)];return {X,Q,z:t[3],D:t.slice(6)};}

function independentProjective(){let d=Array.from({length:2187},(_,v)=>{let o=[];for(let n=0;n<7;n++){o.push(v%3);v=(v/3)|0;}return o;});const enc=w=>w.reduceRight((x,v)=>3*x+v,0);
 const neg=d.map(p=>enc(p.map(x=>(3-x)%3))),canon=x=>Math.min(x,neg[x]),rays=d.map((_,i)=>i).filter(i=>i&&canon(i)===i);
 const addRaw=(a,b)=>enc(d[a].map((x,i)=>(x+d[b][i])%3)),cache=new Map();
 function sec(a,b){let k=Math.min(a,b)*2187+Math.max(a,b);if(!cache.has(k))cache.set(k,[canon(addRaw(a,b)),canon(addRaw(a,neg[b]))]);return cache.get(k);}
 const incidence=(h,p)=>d[h].reduce((s,v,i)=>s+v*d[p][i],0)%3===0;
 function cube(columns){let A=new Set([0]);for(let v of columns){if(A.has(v))continue;let a=[...A];for(let q of a){A.add(addRaw(q,v));A.add(addRaw(q,neg[v]));}}return A;}
 return {d,neg,sec,rays,cube,incidence};}

function tuples(a,k){let r=[];function go(i,b){if(b.length===k){r.push(b);return;}for(let j=i;j<=a.length-(k-b.length);j++)go(j+1,[...b,a[j]]);}go(0,[]);return r;}

function independentlyReduce(X,Q,z,pool,G){
 const K=[...new Set([...X,...Q.flat()])],D=[...X.slice(0,5),...K.filter(x=>!X.includes(x))],badRays=new Set();
 for(let c of tuples(D,4)){let A=G.cube(c);if(A.size!==81)continue;
 let count=D.filter(v=>A.has(v)).length;if(count>=6)throw Error('root forbidden by solid');if(count===5)for(let v of A)badRays.add(v);}
 function accept(y){if(badRays.has(y))return false;let ds=[...D,y],all=new Set([z,...K,y]),rr=new Set([...K,y].flatMap(v=>G.sec(z,v)));
 const required=new Map(Q.map(q=>[q.slice().sort((a,b)=>a-b).join(','),q]));
 let through=new Map();for(let [v,w]of tuples(ds,2))for(let a of G.sec(v,w)){let pairs=through.get(a)||[];
 for(let uv of pairs){const q=[...new Set([v,w,...uv])];if(q.length!==4)throw Error('wrong signed subcap');required.set(q.sort((a,b)=>a-b).join(','),q);}
 pairs.push([v,w]);through.set(a,pairs);}
 let charged=new Set(),pairs=new Set();for(let q of required.values()){let po=new Set();
 for(let [a,b]of tuples(q,2)){let key=Math.min(a,b)*2187+Math.max(a,b);if(pairs.has(key))return false;pairs.add(key);for(let u of G.sec(a,b))po.add(u);}
 if(po.size!==9||[...po].some(v=>all.has(v)||rr.has(v)||charged.has(v)))return false;for(let u of po)charged.add(u);}
 let holes=0;for(const [v,w]of tuples(ds,2))if(!pairs.has(Math.min(v,w)*2187+Math.max(v,w))&&G.sec(v,w).some(u=>rr.has(u)||charged.has(u)))holes++;
 return holes<=2;
 }return pool.filter(accept);}

function exhaustSubset(a,l,t,n,cache) {const key=a*1000+l*35+t;if(cache.has(key))return cache.get(key);const counts=[l,t,a],w=[1,3,4];let minimum=0;
 for(let x=0;x<=l;x++)for(let y=0;y<=t;y++)for(let m=0;m<=a;m++){let ls=[x,y,m],r=x+y+m,b=l+t+a-r,one=0,two=0;
  for(let i=0;i<3;i++){let misses=n-1-9*w[i];one+=(counts[i]-ls[i])*Math.max(0,r-misses);two+=ls[i]*Math.max(0,b-misses);}
  minimum=Math.max(minimum,Math.ceil((Math.max(one,two)-3*(x+3*y+4*m))/2));}
 cache.set(key,minimum);return minimum;}

function stationaryDefects(X,Q,z,y,G){
 const K=[...new Set([...X,...Q.flat(),...(y?[y]:[])])],dense=[...X.slice(0,5),...K.filter(k=>!X.includes(k))];
 const planes=new Map(Q.map(q=>[q.slice().sort((a,b)=>a-b).join(','),q])),secants=new Map();
 for(let edge of tuples(dense,2))for(let v of G.sec(...edge)){let prior=secants.get(v)||[];for(let old of prior){let p=[...new Set([...old,...edge])].sort((a,b)=>a-b);if(p.length!==4)throw Error('unexpected collinearity');planes.set(p.join(','),p);}prior.push(edge);secants.set(v,prior);}
 let reserved=new Set(K.flatMap(x=>G.sec(x,z))),joined=new Set();for(let q of planes.values())for(let [a,b]of tuples(q,2)){joined.add(Math.min(a,b)*2187+Math.max(a,b));for(let t of G.sec(a,b))reserved.add(t);}
 return tuples(dense,2).filter(([a,b])=>!joined.has(Math.min(a,b)*2187+Math.max(a,b))&&G.sec(a,b).some(t=>reserved.has(t)));
}
function explicitRow(desc,X,Q,z,D,G,cache){
 const H=X.slice(0,5),K=[...new Set([...X,...Q.flat()])],known=[...H,...K.filter(v=>!X.includes(v))],j=Q.filter(q=>q.every(v=>!X.slice(5).includes(v))).length;
 if(desc[0]==='defect'){if(desc.length!==2||!['maximum','dense'].includes(desc[1]))throw Error('defect row');
  if(!cache.has('pairs'))cache.set('pairs',[null,...D].map(y=>stationaryDefects(X,Q,z,y,G)));
  const data=cache.get('pairs'),max=desc[1]==='maximum',eligible=p=>!max||p.some(v=>H.includes(v));return {cap:(max?2-j:2)-data[0].filter(eligible).length,values:D.map((y,i)=>data[i+1].filter(p=>p.includes(y)&&eligible(p)).length)};
 }let space,cap;
 if(desc[0]==='line'){let [_,a,b]=desc;if(desc.length!==3||(!K.includes(a)&&a!==z)||!D.includes(b))throw Error('line');space=G.cube([a,b]);if(space.size!==9)throw Error('line rank');cap=1;}
 else if(desc[0]==='pencil'){let [_,a,b,y]=desc;if(desc.length!==4||!H.includes(a)||(!H.includes(b)&&b!==z)||a===b||!D.includes(y)||(b===z&&2-j>1))throw Error('pencil');space=G.cube([a,b,y]);if(space.size!==27)throw Error('pencil rank');cap=1;}
 else if(desc[0]==='solid'){let b=desc.slice(1);if(b.length!==4||b.some(v=>v<=0||v>=2187))throw Error('solid');space=G.cube(b);if(space.size!==81)throw Error('solid rank');cap=5-known.filter(v=>space.has(v)).length;}
 else throw Error('unknown geometry');
 return {cap,values:D.map(y=>Number(space.has(y)))};
}

function repeatProof(cert,X,Q,z,D,G,cuts) {
 let extra=[...new Set(Q.flat().filter(p=>!X.includes(p)))].sort((a,b)=>a-b),K=[...X,...extra],W=K.map((_,i)=>i<5?4:i<18?1:3),need=39-K.length;
 let Qsets=Q.map(q=>new Set(q)),O=new Set(Q.flatMap(q=>tuples(q,2).flatMap(([v,w])=>G.sec(v,w)))),incMap=K.map(x=>Q.filter(q=>q.includes(x))),hcache=new Map();
 function interval(i){if(hcache.has(i))return hcache.get(i);let h=G.rays[i],yes=x=>G.incidence(h,x);
 const known=K.filter(yes),S=new Set(known),zin=Number(yes(z)),base=K.reduce((s,x,j)=>s+(S.has(x)?W[j]:0),0),pIn=Q.filter(q=>q.every(yes)),n4=pIn.length,pMax=pIn.reduce((n,q)=>n+q.filter(x=>X.slice(0,5).includes(x)).length,0),frozen=D.map(x=>Number(yes(x))),capacity=frozen.reduce((a,b)=>a+b,0),allow=[];
 const A=X.slice(0,5).filter(yes).length,F=X.slice(5).filter(yes).length,hiH=extra.filter(yes).length;
 let avail=zin?Math.floor((84-new Set([...O].filter(yes).map(x=>Math.min(x,...G.sec(x,z)))).size)/3):0;
 for(let t=Math.max(0,need-D.length+capacity);t<=Math.min(need,capacity);t++){
 let num=t+S.size,wt=base+3*t+12*zin,heavy=hiH+t;if(wt>75||A+heavy>17||(t<need&&num>29))continue;
 let reqM=0,reqAll=t*Math.max(0,Math.floor((num-20)/2)),ok=true;
 for(let j=0;j<K.length;j++){let x=K[j],val=3*W[j],miss=38-9*W[j],owners=incMap[j],counts=owners.map(q=>q.filter(v=>S.has(v)).length);
  if(S.has(x)){let floor=counts.filter(k=>k===4).length,penalty=counts.filter(k=>k===1).length;
   while(val+2*floor-penalty<num-1-miss)floor++;if(floor>val){ok=false;break;}reqAll+=floor;if(j<5)reqM+=floor;
  }else if(2*val+miss-counts.reduce((a,k)=>a+Math.max(0,2-k),0)<num){ok=false;break;}}
 if(!ok)continue;const cut=exhaustSubset(A,F,heavy,39,cuts);
 for(let qz=0;qz<=avail;qz++){let pn=wt/3-8-qz;if(pn<n4||pn<cut||6*pn>num*(num-1)/2||reqAll>4*pn||reqM>pMax+pn-n4||(zin&&num>37+3*qz))continue;allow.push(t);break;}
 }let result=[frozen,allow];hcache.set(i,result);return result;}
 if('empty'in cert){if(interval(cert.empty)[1].length)throw Error('not empty');return [0,0];}
 const extraCache=new Map();let R=G.rays.length,coeff=new Float64Array(D.length),rhs=0;
 for(let [row,m]of cert.rows){if(!Number.isSafeInteger(m)||m<=0)throw Error('multiplier');if(Array.isArray(row)){let {cap,values}=explicitRow(row,X,Q,z,D,G,extraCache);rhs+=m*cap;for(let j=0;j<D.length;j++)coeff[j]+=m*values[j];}else if(row<2*R){let [f,a]=interval(row%R);if(!a.length)throw Error('invalid interval');let sign=row<R?1:-1;rhs+=m*(sign>0?Math.max(...a):-Math.min(...a));for(let j=0;j<D.length;j++)coeff[j]+=sign*m*f[j];}
 else if(row===2*R||row===2*R+1){let z=row===2*R?1:-1;rhs+=m*need*z;for(let j=0;j<D.length;j++)coeff[j]+=m*z;}else{let k=row-2*R-2;if(k<0||k>=D.length)throw Error('bad unit');coeff[k]+=m;rhs+=m;}}
 let minimum=[...coeff].sort((a,b)=>a-b).slice(0,need).reduce((s,n)=>s+n,0);
 if(!Number.isSafeInteger(rhs)||!Number.isSafeInteger(minimum)||rhs!==cert.rhs||minimum!==cert.selected_minimum||rhs>=minimum)throw Error('unproved separation '+JSON.stringify([rhs,cert.rhs,minimum,cert.selected_minimum]));return [rhs,minimum];
}

const paths=process.argv.slice(2);if(!paths.length)throw Error('provide one or more certificate JSONL chunks');
const G=independentProjective(),cuts=new Map(),seen=new Set();let good=0;
for(let f of paths)for(let line of fs.readFileSync(f,'utf8').trim().split('\n').filter(Boolean)){let e=JSON.parse(line);if(seen.has(e.index))throw Error('overlapping chunk');seen.add(e.index);
 if(!e.rows&&e.empty===undefined)continue;let {X,Q,z,D}=source(e.index),pool=independentlyReduce(X,Q,z,D,G);
 if(pool.length!==e.pool||e.source!==domains[e.index][0]||e.pivot!==z)throw Error('wrong source');
 const [rhs,minimum]=repeatProof(e,X,Q,z,pool,G,cuts);good++;console.log(e.index,pool.length,rhs,minimum);
}
console.log('PASS',good,'exact obstructions among',seen.size,'input pivot placements');

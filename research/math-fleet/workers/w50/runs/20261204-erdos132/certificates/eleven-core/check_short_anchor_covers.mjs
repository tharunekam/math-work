import fs from 'node:fs';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const rows=read('../models.tsv').trim().split(/\r?\n/).map(l=>l.split(/\s+/));
const raw=JSON.parse(read('normalized-small-field-charts.json'));
const charts=JSON.parse(read('short-anchor-covers.json'));
const cases=raw.map(r=>({id:r.id,index:r.index,ratios:r.ratios,modulus:r.modulus}));
const full=charts.map((q,i)=>({...q,modulus:raw[i].modulus}));
function selectedSpokes(rows, configurations,charts){
const atlas=new Map(charts.map(z=>[z.id+":"+z.modulus.join(),new Set(z.old.map(v=>v.join(",")))]));
const range=n=>Array.from({length:n},(_,i)=>i);
function choose(xs,n){return !n?[[]]:xs.flatMap((v,i)=>choose(xs.slice(i+1),n-1).map(t=>[v,...t]));}

function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,i=0;const M=range(n).map(()=>range(n).map(()=>-1));for(const [a,b] of choose(range(n),2))M[a][b]=M[b][a]=Number(word[i++]);return M;}
function solve(id,input,modulus){
const M=table(rows[id][3]),sites=range(M.length),d=modulus.length;
const mod=modulus.map(BigInt);
const zero=Array(d).fill(0n),c=n=>[BigInt(n),...zero.slice(1)],add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(n,a)=>a.map(x=>BigInt(n)*x);
function mul(a,b){let u=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)u[i+j]+=a[i]*b[j];for(let h=u.length-1;h>=d;h--)for(let i=0;i<d;i++)u[h-d+i]-=u[h]*mod[i];return u.slice(0,d);}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);const sq=a=>mul(a,a);const sign=a=>a.join(',');
const palette=input.map(row=>row.map(BigInt));
const dist=(i,j)=>i===j?zero:palette[M[i][j]];
const record=(r)=>JSON.parse(JSON.stringify(r,(_,v)=>typeof v==="bigint"?String(v):v));
let accepted=new Map(),stats={noncollinear:0,collinear:0,old_triples:0,old_consistent:0,new_circumcenters:0,coincident:0,multiple_new:0},witnesses=[];
for(const [a,b,h] of choose(sites,3)){
const A=dist(a,b),C=dist(a,h),T=sub(add(A,C),dist(b,h)),G=sub(scale(4,mul(A,C)),sq(T));
if(eq(G,zero)){stats.collinear++;continue;}stats.noncollinear++;
const basis=sites.map(p=>{const Y=dist(a,p);return [mul(G,Y),sub(add(A,Y),dist(b,p)),sub(add(C,Y),dist(h,p))];});
const old=palette.map(p=>mul(G,p));
function realize(U,V,r0,which){
const S=add(sub(mul(C,sq(U)),mul(T,mul(U,V))),mul(A,sq(V)));
if(which==='old'&&!eq(S,old[r0]))return;
if(which==='old')stats.old_consistent++;else stats.new_circumcenters++;
const alpha=sub(scale(2,mul(C,U)),mul(T,V)),beta=sub(scale(2,mul(A,V)),mul(T,U));
const numer=basis.map(([Y,W,Z])=>sub(sub(add(S,Y),mul(alpha,W)),mul(beta,Z)));
if(numer.some(n=>eq(n,zero))){stats.coincident++;return;}
const colours=numer.map(n=>old.findIndex(p=>eq(n,p)));const fresh=Array.from(new Set(numer.filter((x,i)=>colours[i]<0).map(sign)));
if(fresh.length>1){stats.multiple_new++;return;}const word=colours.map(n=>n<0?4:n).join('');if(!accepted.has(word))accepted.set(word,record({word,anchor:[a,b,h],type:which,numer,denominator:G}));}
realize(A,C,-1,'circumcenter');
if(!atlas.get(id+':'+modulus.join()).has([a,b,h].join(',')))continue;
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){stats.old_triples++;realize(add(A,sub(palette[i],palette[j])),add(C,sub(palette[i],palette[k])),i,'old');}
}return {id,root:rows[id][3],palette:input,modulus,stats,accepted:[...accepted.values()].sort((a,b)=>a.word.localeCompare(b.word))};}
return configurations.map(r=>solve(r.id,r.ratios,r.modulus));}
let noncollinear=0,old=0,uncovered=0;
for(let i=0;i<full.length;i++){const f=raw[i],c=full[i],n=c.n,{prime:p,root:t,values:v}=c.finite,mod=x=>(x%p+p)%p,ev=q=>q.reduceRight((s,z)=>mod(s*t+z),0);if(f.id!==c.id||f.index!==c.index||ev(f.modulus.concat(1))!==0||v.some((z,j)=>z!==ev(f.ratios[j])||z===0)||new Set(v).size!==4)throw Error('bad scalar chart');
const M=Array.from({length:n},()=>Array(n).fill(0));let j=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)M[a][b]=M[b][a]=v[+rows[c.id][3][j++]];
const det=(a,b,c)=>mod(4*M[a][b]*M[a][c]-(M[a][b]+M[a][c]-M[b][c])**2);let count=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let d=b+1;d<n;d++)if(det(a,b,d))count++;if(count!==c.noncollinear||c.old.some(([a,b,d])=>!det(a,b,d)))throw Error('incorrect triangle chart');const miss=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(!c.old.some(z=>!z.includes(a)&&!z.includes(b)))miss.push([a,b]);if(JSON.stringify(miss)!==JSON.stringify(c.uncovered)||miss.length&&!(c.id===5434&&JSON.stringify(miss)==='[[2,3]]'))throw Error('bad two-site cover');old+=c.old.length;noncollinear+=count;uncovered+=miss.length;}
const scans=selectedSpokes(rows,cases,full);for(let i=0;i<scans.length;i++)if(scans[i].stats.noncollinear!==charts[i].noncollinear||scans[i].accepted.map(x=>x.word).join()!==raw[i].words.join())throw Error('signature set');console.log(JSON.stringify({fields:charts.length,centers:noncollinear,old_charts:old,old_trials:old*64,uncovered_pairs:uncovered,words:scans.reduce((a,b)=>a+b.accepted.length,0)}));

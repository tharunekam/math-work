import fs from 'node:fs';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const rows=read('../models.tsv').trim().split(/\r?\n/).map(l=>l.split(/\s+/));
const charts=JSON.parse(read('normalized-small-field-charts.json'));
const original=JSON.parse(read('exact-projective-fields.json')).filter(s=>s.k===4&&s.fields).flatMap(s=>s.fields.map((f,index)=>({id:s.id,index,...f})));
const archive=JSON.parse(read('finite-field-eleven-completions.json'));
function binom(n,k){let x=1n;for(let i=0;i<k;i++)x=x*BigInt(n-i)/BigInt(i+1);return x;}
function transform(p,a,b){return p.map((_,j)=>p.slice(j).reduce((s,c,i)=>s+BigInt(c)*binom(i+j,j)*b**BigInt(i),0n)*a**BigInt(j));}
if(original.length!==charts.length)throw Error('field count');
for(let i=0;i<charts.length;i++){const c=charts[i],f=original[i],d=f.modulus.length,a=BigInt(c.dilation),b=BigInt(c.shift),s=BigInt(c.divisor);if(f.id!==c.id||f.index!==c.index||a<=0n||s<=0n)throw Error('root alignment');let g=transform([...f.modulus,1],a,b);if(g.some((u,j)=>u!==a**BigInt(d)*BigInt([...c.modulus,1][j])))throw Error('modulus');for(let j=0;j<4;j++)if(transform(f.ratios[j],a,b).some((v,l)=>v!==s*BigInt(c.ratios[j][l])))throw Error('palette');}
function rationalExtensions(rows, configurations){
const range=n=>Array.from({length:n},(_,i)=>i);
function choose(xs,n){return !n?[[]]:xs.flatMap((v,i)=>choose(xs.slice(i+1),n-1).map(t=>[v,...t]));}

function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,i=0;const M=range(n).map(()=>range(n).map(()=>-1));for(const [a,b] of choose(range(n),2))M[a][b]=M[b][a]=Number(word[i++]);return M;}
function solve(id,input,modulus){let hi=0n;const single=x=>{let v=x<0n?-x:x;if(v>hi)hi=v;return x;};const see=a=>{for(const v of a){let w=v<0n?-v:v;if(w>hi)hi=w;}return a;};
const M=table(rows[id][3]),sites=range(M.length),d=modulus.length;
const mod=modulus.map(BigInt);
const zero=Array(d).fill(0n),c=n=>[BigInt(n),...zero.slice(1)],add=(a,b)=>a.map((x,i)=>single(x+b[i])),sub=(a,b)=>a.map((x,i)=>single(x-b[i])),scale=(n,a)=>a.map(x=>single(BigInt(n)*x));
function mul(a,b){let u=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)u[i+j]=single(u[i+j]+single(a[i]*b[j]));for(let h=u.length-1;h>=d;h--)for(let i=0;i<d;i++)u[h-d+i]=single(u[h-d+i]-single(u[h]*mod[i]));return u.slice(0,d);}
const eq=(a,b)=>{see(a);see(b);return a.every((x,i)=>x===b[i]);};const sq=a=>mul(a,a);const sign=a=>see(a).join(',');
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
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){stats.old_triples++;realize(add(A,sub(palette[i],palette[j])),add(C,sub(palette[i],palette[k])),i,'old');}
}return {id,root:rows[id][3],spokeHeight:String(hi),palette:input,modulus,stats,accepted:[...accepted.values()].sort((a,b)=>a.word.localeCompare(b.word))};}
return configurations.map(r=>solve(r.id,r.ratios,r.modulus));}
function assemble(scans){
const list=n=>Array.from({length:n},(_,i)=>i);
const cuts=(xs,n)=>n===0?[[]]:xs.flatMap((x,i)=>cuts(xs.slice(i+1),n-1).map(v=>[x,...v]));
return scans.map(scan=>{let hi=0n;const single=x=>{let v=x<0n?-x:x;if(v>hi)hi=v;return x;};const see=a=>{for(const v of a){let w=v<0n?-v:v;if(w>hi)hi=w;}return a;};
const d=scan.modulus.length,mod=scan.modulus.map(BigInt),zero=Array(d).fill(0n),one=[1n,...zero.slice(1)];
const add=(a,b)=>a.map((x,i)=>single(x+b[i])),sub=(a,b)=>a.map((x,i)=>single(x-b[i])),scale=(k,a)=>a.map(x=>single(BigInt(k)*x));
const mul=(a,b)=>{let t=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]=single(t[i+j]+single(a[i]*b[j]));for(let j=t.length-1;j>=d;j--)for(let i=0;i<d;i++)t[j-d+i]=single(t[j-d+i]-single(t[j]*mod[i]));return t.slice(0,d);};
const sq=a=>mul(a,a),eq=(a,b)=>{see(a);see(b);return a.every((x,i)=>x===b[i]);};
const fractionEq=(a,b)=>eq(mul(a[0],b[1]),mul(a[1],b[0]));
const w=scan.root,pal=scan.palette.map(t=>t.map(BigInt)),n=(1+Math.sqrt(1+8*w.length))/2,N=list(n),m=N.map(()=>N.map(()=>zero));let k=0;for(const [a,b] of cuts(N,2))m[a][b]=m[b][a]=pal[+w[k++]];
const det=([a,b,c])=>sub(scale(4,mul(m[a][b],m[a][c])),sq(sub(add(m[a][b],m[a][c]),m[b][c])));
const lines=[];let maxLine=0;for(const [a,b] of cuts(N,2)){let line=N.filter(c=>eq(det([a,b,c]),zero));maxLine=Math.max(maxLine,line.length);if(line.length>=n-2&&!lines.some(x=>x.join()===line.join()))lines.push(line);}
const partial=lines.map(L=>{const outside=N.filter(i=>!L.includes(i));if(outside.length!==2)return {line:L,outside};const [a,b]=L,[c,h]=outside,T=sub(add(m[a][h],m[b][c]),add(m[a][c],m[b][h]));return {line:L,outside,parallel:eq(sub(scale(4,mul(m[a][b],m[c][h])),sq(T)),zero)};});
const [a,b,c]=cuts(N,3).find(t=>!eq(det(t),zero)),A=m[a][b],C=m[a][c],T=sub(add(A,C),m[b][c]),G=det([a,b,c]);
const groups=[];for(const row of scan.accepted){let s=row.word.indexOf('4');if(s<0)continue;const d=row.denominator.map(BigInt),nu=row.numer.map(v=>v.map(BigInt));const D=[nu[s],d];let g=groups.find(gr=>fractionEq(gr.D,D));if(!g){g={D,pts:[]};groups.push(g);}g.pts.push({word:row.word,den:d,U:sub(add(mul(A,d),nu[a]),nu[b]),V:sub(add(mul(C,d),nu[a]),nu[c])});}
let attempts=0,compatible=0,bad=0,allrare={};
for(const {D,pts} of groups){const label=r=>{let i=pal.findIndex(x=>eq(mul(x,r[1]),r[0]));return i>=0?i:fractionEq(r,D)?4:-1;};const edges=pts.map(x=>pts.map(y=>{let den=mul(x.den,y.den),du=sub(mul(x.U,y.den),mul(y.U,x.den)),dv=sub(mul(x.V,y.den),mul(y.V,x.den));return label([add(sub(mul(C,sq(du)),mul(T,mul(du,dv))),mul(A,sq(dv))),mul(G,sq(den))]);}));for(const choice of cuts(list(pts.length),11-n)){attempts++;const ls=cuts(choice,2).map(([i,j])=>edges[i][j]);if(ls.includes(-1))continue;compatible++;let all=w+choice.map(i=>pts[i].word).join('')+ls.join('');if(all.length!==55)throw Error("wrong edge count");let h=list(5).map(c=>[...all].filter(v=>+v===c).length);let rare=h.filter(v=>v>0&&v<=11).length;allrare[rare]=(allrare[rare]||0)+1;if(h.slice(0,4).every(v=>v>=12)&&h[4]>=2&&h[4]<=7)bad++;}}
return {id:scan.id,joinHeight:String(hi),rootsites:n,maxLine,exceptionalLines:partial,candidates:scan.accepted.length,attempts,compatible,rareSpectrum:allrare,markedCounterexamples:bad};});}
function modularSpokes(rows, configurations){
const range=n=>Array.from({length:n},(_,i)=>i);
function choose(xs,n){return !n?[[]]:xs.flatMap((v,i)=>choose(xs.slice(i+1),n-1).map(t=>[v,...t]));}

function table(word){let n=(1+Math.sqrt(1+8*word.length))/2,i=0;const M=range(n).map(()=>range(n).map(()=>-1));for(const [a,b] of choose(range(n),2))M[a][b]=M[b][a]=Number(word[i++]);return M;}
function solve(id,input,modulus){
const M=table(rows[id][3]),sites=range(M.length),d=modulus.length;
const mod=modulus.map(BigInt),wrap=x=>BigInt.asUintN(64,x);
const zero=Array(d).fill(0n),c=n=>[BigInt(n),...zero.slice(1)],add=(a,b)=>a.map((x,i)=>wrap(x+b[i])),sub=(a,b)=>a.map((x,i)=>wrap(x-b[i])),scale=(n,a)=>a.map(x=>wrap(BigInt(n)*x));
function mul(a,b){let u=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)u[i+j]+=a[i]*b[j];for(let h=u.length-1;h>=d;h--)for(let i=0;i<d;i++)u[h-d+i]-=u[h]*mod[i];return u.slice(0,d).map(wrap);}
const eq=(a,b)=>a.every((x,i)=>x===b[i]);const sq=a=>mul(a,a);const sign=a=>a.join(',');
const palette=input.map(row=>row.map(v=>wrap(BigInt(v))));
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
for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){stats.old_triples++;realize(add(A,sub(palette[i],palette[j])),add(C,sub(palette[i],palette[k])),i,'old');}
}return {id,root:rows[id][3],palette:input,modulus,stats,accepted:[...accepted.values()].sort((a,b)=>a.word.localeCompare(b.word))};}
return configurations.map(r=>solve(r.id,r.ratios,r.modulus));}
function modularJoins(scans){
const list=n=>Array.from({length:n},(_,i)=>i);
const cuts=(xs,n)=>n===0?[[]]:xs.flatMap((x,i)=>cuts(xs.slice(i+1),n-1).map(v=>[x,...v]));
return scans.map(scan=>{
const wrap=x=>BigInt.asUintN(64,x),d=scan.modulus.length,mod=scan.modulus.map(BigInt),zero=Array(d).fill(0n),one=[1n,...zero.slice(1)];
const add=(a,b)=>a.map((x,i)=>wrap(x+b[i])),sub=(a,b)=>a.map((x,i)=>wrap(x-b[i])),scale=(k,a)=>a.map(x=>wrap(BigInt(k)*x));
const mul=(a,b)=>{let t=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];for(let j=t.length-1;j>=d;j--)for(let i=0;i<d;i++)t[j-d+i]-=t[j]*mod[i];return t.slice(0,d).map(wrap);};
const sq=a=>mul(a,a),eq=(a,b)=>a.every((x,i)=>x===b[i]);
const fractionEq=(a,b)=>eq(mul(a[0],b[1]),mul(a[1],b[0]));
const w=scan.root,pal=scan.palette.map(t=>t.map(v=>wrap(BigInt(v)))),n=(1+Math.sqrt(1+8*w.length))/2,N=list(n),m=N.map(()=>N.map(()=>zero));let k=0;for(const [a,b] of cuts(N,2))m[a][b]=m[b][a]=pal[+w[k++]];
const det=([a,b,c])=>sub(scale(4,mul(m[a][b],m[a][c])),sq(sub(add(m[a][b],m[a][c]),m[b][c])));
const lines=[];let maxLine=0;for(const [a,b] of cuts(N,2)){let line=N.filter(c=>eq(det([a,b,c]),zero));maxLine=Math.max(maxLine,line.length);if(line.length>=n-2&&!lines.some(x=>x.join()===line.join()))lines.push(line);}
const partial=lines.map(L=>{const outside=N.filter(i=>!L.includes(i));if(outside.length!==2)return {line:L,outside};const [a,b]=L,[c,h]=outside,T=sub(add(m[a][h],m[b][c]),add(m[a][c],m[b][h]));return {line:L,outside,parallel:eq(sub(scale(4,mul(m[a][b],m[c][h])),sq(T)),zero)};});
const [a,b,c]=cuts(N,3).find(t=>!eq(det(t),zero)),A=m[a][b],C=m[a][c],T=sub(add(A,C),m[b][c]),G=det([a,b,c]);
const groups=[];for(const row of scan.accepted){let s=row.word.indexOf('4');if(s<0)continue;const d=row.denominator.map(BigInt),nu=row.numer.map(v=>v.map(BigInt));const D=[nu[s],d];let g=groups.find(gr=>fractionEq(gr.D,D));if(!g){g={D,pts:[]};groups.push(g);}g.pts.push({word:row.word,den:d,U:sub(add(mul(A,d),nu[a]),nu[b]),V:sub(add(mul(C,d),nu[a]),nu[c])});}
let attempts=0,compatible=0,bad=0,allrare={};
for(const {D,pts} of groups){const label=r=>{let i=pal.findIndex(x=>eq(mul(x,r[1]),r[0]));return i>=0?i:fractionEq(r,D)?4:-1;};const edges=pts.map(x=>pts.map(y=>{let den=mul(x.den,y.den),du=sub(mul(x.U,y.den),mul(y.U,x.den)),dv=sub(mul(x.V,y.den),mul(y.V,x.den));return label([add(sub(mul(C,sq(du)),mul(T,mul(du,dv))),mul(A,sq(dv))),mul(G,sq(den))]);}));for(const choice of cuts(list(pts.length),11-n)){attempts++;const ls=cuts(choice,2).map(([i,j])=>edges[i][j]);if(ls.includes(-1))continue;compatible++;let all=w+choice.map(i=>pts[i].word).join('')+ls.join('');if(all.length!==55)throw Error("wrong edge count");let h=list(5).map(c=>[...all].filter(v=>+v===c).length);let rare=h.filter(v=>v>0&&v<=11).length;allrare[rare]=(allrare[rare]||0)+1;if(h.slice(0,4).every(v=>v>=12)&&h[4]>=2&&h[4]<=7)bad++;}}
return {id:scan.id,rootsites:n,maxLine,exceptionalLines:partial,candidates:scan.accepted.length,attempts,compatible,rareSpectrum:allrare,markedCounterexamples:bad};});}
const exact=rationalExtensions(rows,charts),wide=modularSpokes(rows,charts),joins=assemble(exact),small=modularJoins(wide);let peak=0n;for(let i=0;i<charts.length;i++){const c=charts[i];if(exact[i].spokeHeight!==c.spoke_bound||joins[i].joinHeight!==c.pair_bound)throw Error('integer height');for(const h of [c.spoke_bound,c.pair_bound])if(BigInt(h)>peak)peak=BigInt(h);const {joinHeight,...bare}=joins[i];if(JSON.stringify(bare)!==JSON.stringify(archive[i])||JSON.stringify(small[i])!==JSON.stringify(bare))throw Error('full link tables');const words=s=>s.accepted.map(l=>l.word).join();if(words(exact[i])!==c.words.join()||words(wide[i])!==c.words.join()||JSON.stringify(exact[i].stats)!==JSON.stringify(wide[i].stats))throw Error('star test');}if(peak>=2n**53n)throw Error('53-bit limit');console.log(JSON.stringify({fields:charts.length,maximum_absolute_integer:String(peak),spokes:charts.reduce((s,r)=>s+r.words.length,0),compatible:joins.reduce((s,r)=>s+r.compatible,0),counterexamples:joins.reduce((s,r)=>s+r.markedCounterexamples,0)}));

import fs from 'node:fs';
import {rationalExtensions} from './extend_finite_spectrum_roots.mjs';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const rows=read('../models.tsv').trim().split(/\r?\n/).map(l=>l.split(/\s+/));
const cases=JSON.parse(read('exact-projective-fields.json')).filter(r=>r.k===4&&r.fields).flatMap(r=>r.fields.map((f,index)=>({id:r.id,index,...f})));
function fifthGroups(scans){
const list=n=>Array.from({length:n},(_,i)=>i);
const cuts=(xs,n)=>n===0?[[]]:xs.flatMap((x,i)=>cuts(xs.slice(i+1),n-1).map(v=>[x,...v]));
return scans.map(scan=>{
const d=scan.modulus.length,mod=scan.modulus.map(BigInt),zero=Array(d).fill(0n),one=[1n,...zero.slice(1)];
const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]),scale=(k,a)=>a.map(x=>BigInt(k)*x);
const mul=(a,b)=>{let t=Array(2*d-1).fill(0n);for(let i=0;i<d;i++)for(let j=0;j<d;j++)t[i+j]+=a[i]*b[j];for(let j=t.length-1;j>=d;j--)for(let i=0;i<d;i++)t[j-d+i]-=t[j]*mod[i];return t.slice(0,d);};
const sq=a=>mul(a,a),eq=(a,b)=>a.every((x,i)=>x===b[i]);
const fractionEq=(a,b)=>eq(mul(a[0],b[1]),mul(a[1],b[0]));
const w=scan.root,pal=scan.palette.map(t=>t.map(BigInt)),n=(1+Math.sqrt(1+8*w.length))/2,N=list(n),m=N.map(()=>N.map(()=>zero));let k=0;for(const [a,b] of cuts(N,2))m[a][b]=m[b][a]=pal[+w[k++]];
const det=([a,b,c])=>sub(scale(4,mul(m[a][b],m[a][c])),sq(sub(add(m[a][b],m[a][c]),m[b][c])));
const lines=[];let maxLine=0;for(const [a,b] of cuts(N,2)){let line=N.filter(c=>eq(det([a,b,c]),zero));maxLine=Math.max(maxLine,line.length);if(line.length>=n-2&&!lines.some(x=>x.join()===line.join()))lines.push(line);}
const partial=lines.map(L=>{const outside=N.filter(i=>!L.includes(i));if(outside.length!==2)return {line:L,outside};const [a,b]=L,[c,h]=outside,T=sub(add(m[a][h],m[b][c]),add(m[a][c],m[b][h]));return {line:L,outside,parallel:eq(sub(scale(4,mul(m[a][b],m[c][h])),sq(T)),zero)};});
const [a,b,c]=cuts(N,3).find(t=>!eq(det(t),zero)),A=m[a][b],C=m[a][c],T=sub(add(A,C),m[b][c]),G=det([a,b,c]);
const groups=[];for(const row of scan.accepted){let s=row.word.indexOf('4');if(s<0)continue;const d=row.denominator.map(BigInt),nu=row.numer.map(v=>v.map(BigInt));const D=[nu[s],d];let g=groups.find(gr=>fractionEq(gr.D,D));if(!g){g={D,pts:[]};groups.push(g);}g.pts.push({word:row.word,den:d,U:sub(add(mul(A,d),nu[a]),nu[b]),V:sub(add(mul(C,d),nu[a]),nu[c])});}
return {id:scan.id,n,root:w,groups:groups.map(q=>({length:q.D.map(a=>a.map(String)),stars:q.pts.map(s=>s.word)}))};});}
const scans=rationalExtensions(rows,cases),groups=fifthGroups(scans);
const expected=JSON.parse(read('field-star-radius-groups.json'));
if(JSON.stringify(groups)!==JSON.stringify(expected)) throw Error('radius partition');
const witnesses=JSON.parse(read('rational-long-pair-witnesses.json'));
function choose(xs,n){if(n===0)return [[]];return xs.flatMap((x,i)=>choose(xs.slice(i+1),n-1).map(s=>[x,...s]));}
let picked=0,remain=0,used=new Set;
for(const root of groups){const n=root.n,t=11-n,budget=t*(t-1)/2,proof=witnesses.find(w=>w.id===root.id);
for(const g of root.groups)for(const stars of choose(g.stars,t)){picked++;const letters=[...root.root,...stars.join('')],hist=[0,1,2,3,4].map(c=>letters.filter(v=>+v===c).length);if(hist[4]>7||hist.slice(0,4).reduce((s,v)=>s+Math.max(0,12-v),0)>budget)continue;
remain++;if(!proof||g.length[0].length!==1||BigInt(g.length[0][0])!==9n*BigInt(g.length[1][0]))throw Error('nonrational surviving group');
const rec=proof.proposals.find(p=>p.stars.join()===stars.join());if(!rec)throw Error('uncovered quota survivor');const witness=proof.triples[rec.witness];const [x,y]=witness.pair;if(!stars.includes(x)||!stars.includes(y)||x===y)throw Error('improper pair');const pal=proof.palette.concat(9);let i=0,M=Array.from({length:n},()=>Array(n).fill(0));for(let s=0;s<n;s++)for(let j=s+1;j<n;j++)M[s][j]=M[j][s]=pal[+root.root[i++]];const [a,b,c]=proof.base,A=M[a][b],C=M[a][c],T=A+C-M[b][c],G=4*A*C-T*T;const U=w=>A+pal[+w[a]]-pal[+w[b]],V=w=>C+pal[+w[a]]-pal[+w[c]];const du=U(x)-U(y),dv=V(x)-V(y),v=C*du*du-T*du*dv+A*dv*dv;if(G<=0||v<=9*G||v*Number(witness.length_sq[1])!==G*Number(witness.length_sq[0]))throw Error('diameter comparison');used.add(root.id+':'+rec.witness);}}
if(picked!==234||remain!==65||used.size!==30)throw Error('incomplete coverage');console.log(JSON.stringify({field_cases:groups.length,radius_groups:groups.reduce((a,b)=>a+b.groups.length,0),star_choices:picked,quota_survivors:remain,strictly_longer_pairs:used.size}));

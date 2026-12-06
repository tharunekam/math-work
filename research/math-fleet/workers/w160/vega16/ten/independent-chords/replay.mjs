import fs from 'node:fs';
import {createHash} from 'node:crypto';

function checkLines(V,edges){const ed=edges.map(([i,j])=>1<<i|1<<j),ind=Array.from({length:1024},(_,i)=>i).filter(i=>!ed.some(x=>(x&i)===x)),adj=Array.from({length:10},(_,i)=>edges.reduce((s,[a,b])=>a===i?s|1<<b:b===i?s|1<<a:s,0));
const mass=Array.from({length:1024},(_,m)=>V.map(v=>v.reduce((a,x,i)=>a+(m>>i&1)*x,0))),D=V[0].reduce((a,b)=>a+b),L=D*D/50,mask=[];
for(const i of ind){const places=ind.filter(j=>!(i&j)&&j);for(const j of places)for(const p of [3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24]){const R=[V.map((_,v)=>mass[i|j][v]-D/2)];for(let k=0;k<10;k++)if(j>>k&1)R.push(V.map((_,v)=>2*L*p-L*(D/2-mass[i][v])-p*p*mass[adj[k]&i][v]));if(R.every(r=>r.some(x=>x>=0)))mask.push({i,j,p,R})}};
const bad=[],ok=[],hist={},gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
for(let i=0;i<78;i++)for(let j=i+1;j<78;j++){const z=[];for(let ai=0;ai<mask.length;ai++){let ln=0,ld=1,rn=1,rd=1;for(const row of mask[ai].R){let a=row[i],b=row[j];if(a<0&&b<0){rn=-1;break}if(a<0){if((-a)*ld>ln*(b-a)){ln=-a;ld=b-a}}if(b<0){if(a*rd<rn*(a-b)){rn=a;rd=a-b}}};if(rn*ld>=ln*rd)z.push([ln,ld,rn,rd,ai])}
z.sort((a,b)=>a[0]*b[1]-a[1]*b[0]);let n=0,d=1,c=0,k=0,path=[];while(n<d){let p=n,q=d,choice=-1;while(k<z.length&&z[k][0]*d<=z[k][1]*n){if(z[k][2]*q>z[k][3]*p){p=z[k][2];q=z[k][3];choice=z[k][4]}k++}if(choice<0)break;let a=mask[choice];const div=gcd(p,q);p/=div;q/=div;path.push([p,q,a.i,a.j,a.p]);n=p;d=q;c++}
if(n===d){ok.push([i,j,path]);hist[c]=(hist[c]??0)+1}else bad.push([i,j,n,d]);}return{ok,bad,hist,mask:mask.length}
}

function replay(poly,rows){const vs=poly.vertices,E=poly.graphs.find(q=>q.key===poly.target).edges,seen=new Set(),tangencies={},occ={};let pieces=0,endpoints=0,comparisons=0;for(const [i,j,path] of rows){if(!(i>=0&&i<j&&j<78)||seen.has(i+','+j))throw Error('chord id');seen.add(i+','+j);let prev=0n,den=1n;for(const [num,denom,A,B,T]of path){const n=BigInt(num),d=BigInt(denom),t=BigInt(T);if(!(0n<d&&n<=d&&prev*d<n*den&&t>0n&&Number.isInteger(A)&&Number.isInteger(B)&&A>=0&&B>=0&&A<1024&&B<1024&&(A&B)===0))throw Error('interval or masks');for(const [u,v]of E)if((A>>u&1)&&(A>>v&1)||(B>>u&1)&&(B>>v&1))throw Error('independence');for(const [q,k]of [[prev,den],[n,d]]){endpoints++;const w=vs[i].map((x,h)=>BigInt(x)*(k-q)+BigInt(vs[j][h])*q);if(w.some(x=>x<0n)||w.reduce((x,y)=>x+y,0n)!==60n*k)throw Error('capacity');const U=30n*k-w.reduce((s,x,i)=>s+(A>>i&1?x:0n),0n);const avail=w.reduce((s,x,i)=>s+(B>>i&1?x:0n),0n);if(U<0n||U>avail)throw Error('fill amount');for(let v=0;v<10;v++)if(B>>v&1){const land=E.reduce((s,[i,j])=>s+(i===v&&(A>>j&1)?w[j]:j===v&&(A>>i&1)?w[i]:0n),0n);if(72n*U+t*t*land>144n*t*k)throw Error('support');comparisons++}}tangencies[T]=(tangencies[T]??0)+1;pieces++;prev=n;den=d}if(prev!==den)throw Error('incomplete segment');occ[path.length]=(occ[path.length]??0)+1}if(seen.size!==78*77/2)throw Error('missing chord');return{vertices:78,chords:seen.size,one:occ[1],two:occ[2],pieces,checked_endpoints:endpoints,supporting_inequalities:comparisons,tangencies}}

const raw=fs.readFileSync(new URL('../polytope.json',import.meta.url));
if(createHash('sha256').update(raw).digest('hex')!=='fe074cc9127f6228ad9d0ebc68a1d7328a1c0e4318b4e79c98a8ebc90da16d07')throw Error('source digest');
const poly=JSON.parse(raw),edges=poly.graphs.find(g=>g.key===poly.target).edges;
const candidate=checkLines(poly.vertices,edges);
if(candidate.bad.length)throw Error('uncovered chord');
const audit=replay(poly,candidate.ok),expected=JSON.parse(fs.readFileSync(new URL('receipt.json',import.meta.url)));
if(JSON.stringify(audit)!==JSON.stringify(expected))throw Error('receipt mismatch');
if(process.argv[2])fs.writeFileSync(process.argv[2],JSON.stringify(candidate.ok)+'\n');
console.log(JSON.stringify(audit,null,2));

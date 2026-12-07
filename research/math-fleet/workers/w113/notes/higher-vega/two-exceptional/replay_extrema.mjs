import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
const sha = data => createHash('sha256').update(data).digest('hex');
const read = name => readFileSync(new URL(name, import.meta.url));
function auditPhysical(rows,supports,strict=false){
const edges=[];function ad(i,j){if(i>j)return ad(j,i);if(i===j)return false;if(j<8)return j-i>=3&&j-i<=5;if(i<8)return j<14&&(j-8)%3===Math.floor(i/3);if(j<14)return j-i===1||j-i===5;if(i<14)return (i-8)%2===j-14;return i===14&&j===15}for(let i=0;i<16;i++)for(let j=i+1;j<16;j++)if(ad(i,j))edges.push([i,j]);if(edges.length!==41)throw Error('graph');
const gcd=(a,b)=>b?gcd(b,a%b):a,ug=(m)=>Array.from({length:16},(_,i)=>m>>i&1),sum=x=>x.reduce((a,b)=>a+b,0),mid=(a,b)=>{let x=sum(a),y=sum(b),q=a.map((v,i)=>v*y+b[i]*x),g=q.reduce(gcd,0);return q.map(v=>v/g)};
const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]],seen=new Set,weak=[];let leaves=0,joins=0,max=[0n,1n],worse=null,maxdepth=0,strictweak=[];
function convert(w,code){if(!Number.isSafeInteger(code)||code<0||code>65535*17+16)throw Error('selector code');let m=Math.floor(code/17),p=code%17-1,n=sum(w),d=2*n,x=w.map((a,i)=>((m>>i)&1)?2*a:0);if(x.some((v,i)=>((m>>i)&1)&&v===0))throw Error('full');let t=n-sum(x);if(p===-1){if(t!==0)throw Error('mass')}else{if(m>>p&1||t<=0||t>=2*w[p])throw Error('pivot '+[m,p,t,w[p]]);x[p]=t}if(sum(x)!==n||x.some((v,i)=>v<0||v>2*w[i]))throw Error('capacity');return [x,d]}
function process(v,z,h,row){if(z[0]==='s'){let i=z[1],j=z[2],k=3-i-j;if(!Number.isInteger(i)||!Number.isInteger(j)||i>=j||i<0||j>2||k<0||k>2||z.length!==5)throw Error('route');const m=mid(v[i],v[j]);joins++;process([v[i],m,v[k]],z[3],h+1,row);process([m,v[j],v[k]],z[4],h+1,row);return}if(z[0]==='h')z=z.slice(1);if(z.length!==3)throw Error('leaf');leaves++;maxdepth=Math.max(h,maxdepth);const alloc=z.map((c,i)=>convert(v[i],c));let den=alloc.map(o=>o[1]).reduce((x,y)=>x/gcd(x,y)*y,1),P=alloc.map(o=>o[0].map(x=>BigInt(x)*BigInt(den/o[1]))),energy=(x,y)=>edges.reduce((s,[i,j])=>s+x[i]*y[j]+x[j]*y[i],0n),d0=2n*BigInt(den)**2n;if(!Number.isSafeInteger(den)||alloc.some(o=>den%o[1]!==0))throw Error('denominator');let a=energy(P[0],P[0]),b=energy(P[0],P[1]),c=energy(P[0],P[2]),d=energy(P[1],P[1]),e=energy(P[1],P[2]),f=energy(P[2],P[2]);let worst=[a,1n];function hit(n,q=1n){if(n*worst[1]>q*worst[0])worst=[n,q]}hit(d);hit(f);for(const [v,m,w] of [[a,b,d],[a,c,f],[d,e,f]])if(m>v&&m>w){let q=2n*m-v-w;hit(v*q+(m-v)**2n,q)}const A=a-2n*c+f,B=b-c-e+f,C=d-2n*e+f,D=c-f,E=e-f,det=A*C-B*B;if(A<0n&&det>0n){let x=B*E-C*D,y=B*D-A*E;if(x>0n&&y>0n&&x+y<det)hit(f*det+D*x+E*y,det)}
let [n,q]=worst;q*=d0;if(50n*n>q)weak.push(row);if(50n*n>=q)strictweak.push(row);
if(n*max[1]>max[0]*q){max=[n,q];worse=row}}
for(const row of rows){let [k,u,v,s]=row,m=supports[k],o=permutations[s];if(!(u<v&&m>>u&1&&m>>v&1)||!o||seen.has([k,u,v,s].join(',')))throw Error('key');seen.add([k,u,v,s].join(','));let groups=[m^(1<<u)^(1<<v),1<<u,1<<v],t=[groups[o[0]],groups[o[0]]|groups[o[1]],m].map(ug);let z=row.length===5?row[4]:row.slice(4);process(t,z,0,row.slice(0,4))}let gg=gcd(max[0],max[1]);return {rows:rows.length,leaves,joins,maxdepth,maximum:[String(max[0]/gg),String(max[1]/gg)],maximizing:worse,failed:weak,equalities:strictweak,edges:edges.length}}


const manifest=JSON.parse(read('manifest.json'));
const domainData=read(manifest.residual_domains.file);
if(sha(domainData)!==manifest.residual_domains.sha256)throw Error('residual-domain hash');
const supports=JSON.parse(domainData).remaining;
if(JSON.stringify(supports)!==JSON.stringify(manifest.supports)||new Set(supports).size!==108)throw Error('domain identity');
const rows=[];
for(const part of manifest.parts){const raw=read(part.name);if(sha(raw)!==part.sha256)throw Error(part.name);const chunk=JSON.parse(raw);if(chunk.length!==part.rows)throw Error('size');for(const r of chunk)rows.push(r)}
const count=supports.reduce((sum,m)=>{const n=m.toString(2).replaceAll('0','').length;return sum+3*n*(n-1)},0);
if(count!==rows.length||count!==manifest.orders)throw Error('parameter domain missing');
const result=auditPhysical(rows,supports);
if(result.failed.length||result.equalities.length||result.maximum.join('/')!==manifest.bound.join('/')||
   result.leaves!==manifest.terminal_triangles||result.joins!==manifest.bisections||result.maxdepth!==manifest.maximum_depth)throw Error(JSON.stringify(result));
console.log(JSON.stringify(result,null,2));

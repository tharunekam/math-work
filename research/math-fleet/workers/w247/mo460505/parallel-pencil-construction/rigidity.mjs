import assert from 'node:assert/strict';
function problem(){
 const B=Array.from({length:11},(_,i)=>[0,2,6,7,8,10].map(x=>(x+i)%11).sort((a,b)=>a-b)),pair=(i,j)=>j*(j-1)/2+i,T=[],c=[],n=[0,0,0];function gen(i){if(i===6){T.push(c.slice());return;}for(let k=0;k<Math.min(3,2+Math.max(-1,...c));k++)if(n[k]<3){n[k]++;c.push(k);gen(i+1);c.pop();n[k]--;}}gen(0);
 const options=B.map(r=>T.map(v=>{let a=0,b=0;for(let i=0;i<6;i++)for(let j=0;j<i;j++)if(v[j]===v[i]){const h=pair(r[j],r[i]);if(h<32)a^=1<<h;else b^=1<<(h-32);}return[a,b];}));return {B,T,options};}
function f2(eqs,n){const hi=1n<<BigInt(n),p=Array(n).fill(0n),reduce=y=>{for(let i=n-1;i>=0;i--)if(p[i]&&(y>>BigInt(i)&1n))y^=p[i];return y;};for(let x of eqs){x=reduce(x);const z=x&(hi-1n);if(!z){if(x&hi)return null;continue;}p[z.toString(2).length-1]=x;}
function back(s){for(let i=0;i<n;i++)if(p[i]){let t=0;for(let v=s&p[i];v;v&=v-1n)t^=1;if(t)s|=1n<<BigInt(i);}return s&(hi-1n);}
return {point:back(hi),basis:p.flatMap((r,i)=>r?[]:[back(1n<<BigInt(i))])};}
function biplaneAut(P){const {B}=P,V=Array.from({length:11},(_,i)=>i),aut=[],f=[],seen=Array(11).fill(false),members=B.map(s=>s.reduce((m,i)=>m|(1<<i),0)),masks=[];for(let k=0;k<=11;k++){const m=(1<<k)-1;masks[k]=members.map(x=>x&m).sort((a,b)=>a-b).join('/');}
function go(){const l=f.length,tag=members.map(x=>f.reduce((m,v,j)=>m|((x>>v&1)<<j),0)).sort((a,b)=>a-b).join('/');if(tag!==masks[l])return;if(l===11){aut.push(f.slice());return;}for(const j of V)if(!seen[j]){seen[j]=true;f.push(j);go();f.pop();seen[j]=false;}}go();return aut;}
function paGroups(P){const aut=biplaneAut(P),V=[0,1,2,3,4,5,6,7,8,9,10],id=aut.findIndex(p=>p.join()===V.join()),index=new Map(aut.map((s,i)=>[s.join(),i])),m=aut.map(s=>Uint16Array.from(aut,q=>index.get(s.map(x=>q[x]).join()))),inv=m.map(r=>r.indexOf(id));
 const generated=gs=>{const Q=[id],s=new Set(Q);for(let i=0;i<Q.length;i++)for(const g of gs){const a=m[Q[i]][g];if(!s.has(a)){s.add(a);Q.push(a);}}return Q.sort((a,b)=>a-b);};
 const ord=aut.map((g,i)=>generated([i]).length),reps=[],seen=new Set;function add(gs){const H=generated(gs),t=H.join();if(seen.has(t))return;for(let a=0;a<aut.length;a++)seen.add(H.map(g=>m[m[inv[a]][g]][a]).sort((i,j)=>i-j).join());reps.push({gen:gs,H});}
 add([]);for(let c=0;c<reps.length;c++){const t=reps[c];if(t.H.length>=60)continue;const skip=new Set(t.H);for(let g=0;g<aut.length;g++)if(!skip.has(g)){for(const a of t.H)for(const b of t.H)skip.add(m[m[a][g]][b]);add(t.gen.concat(g));}}
 return {aut,reps:reps.map(r=>({H:r.H,gen:r.gen,ords:r.gen.map(i=>ord[i])}))};}

const P=problem(),G=paGroups(P),classes=G.reps.filter(H=>H.H.length===2);assert.equal(classes.length,1);
const g=G.aut[classes[0].gen[0]],fixed=P.B.filter(r=>r.map(i=>g[i]).sort((a,b)=>a-b).join()===r.join());
assert.deepEqual(g,[0,1,5,3,7,2,8,4,6,10,9]);
const meet=(i,j)=>fixed.filter(r=>r.includes(i)&&r.includes(j));
assert.equal(meet(0,3).length,1);assert.equal(meet(9,10).length,1);assert.deepEqual(meet(0,3),meet(9,10));
function internal(inactive){const rows=P.B.map(r=>r.filter(i=>i!==inactive)),idx=new Map;
 let n=0;for(const [b,r]of rows.entries())for(const i of r)idx.set(b+'/'+i,n++);
 const full=1n<<BigInt(n),equations=rows.map((r,b)=>1n<<BigInt(idx.get(b+'/'+r[0])));
 for(let i=0;i<11;i++)for(let j=0;j<i;j++)if(i!==inactive&&j!==inactive){let q=full;for(let b=0;b<11;b++)if(rows[b].includes(i)&&rows[b].includes(j))q^=(1n<<BigInt(idx.get(b+'/'+i)))^(1n<<BigInt(idx.get(b+'/'+j)));equations.push(q);}
 const x=f2(equations,n);assert(x);const all=[x.point];for(const y of x.basis)all.push(...all.map(w=>w^y));const balanced=Array(12).fill(0);
 for(const y of all){for(const e of equations){let v=e&(y|full),p=0;while(v){p^=1;v&=v-1n;}assert.equal(p,0);}
 const good=rows.filter((r,b)=>{const w=r.reduce((s,i)=>s+Number(y>>BigInt(idx.get(b+'/'+i))&1n),0);return Math.min(w,r.length-w)===Math.floor(r.length/2);}).length;balanced[good]++;}
 assert.equal(x.basis.length,10);assert.equal(balanced[11],0);return {inactive,incidences:n,dimension:x.basis.length,solutions:all.length,balancedSupports:balanced};}
const cases=[internal(-1),internal(0)];for(let j=1;j<11;j++){const q=internal(j);assert.equal(q.balancedSupports[11],0);}
console.log(JSON.stringify({involution:g,fixedSupports:fixed,internal:cases}));

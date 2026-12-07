import assert from 'node:assert/strict';
function problem(){
 const B=Array.from({length:11},(_,i)=>[0,2,6,7,8,10].map(x=>(x+i)%11).sort((a,b)=>a-b)),pair=(i,j)=>j*(j-1)/2+i,T=[],c=[],n=[0,0,0];function gen(i){if(i===6){T.push(c.slice());return;}for(let k=0;k<Math.min(3,2+Math.max(-1,...c));k++)if(n[k]<3){n[k]++;c.push(k);gen(i+1);c.pop();n[k]--;}}gen(0);
 const options=B.map(r=>T.map(v=>{let a=0,b=0;for(let i=0;i<6;i++)for(let j=0;j<i;j++)if(v[j]===v[i]){const h=pair(r[j],r[i]);if(h<32)a^=1<<h;else b^=1<<(h-32);}return[a,b];}));return {B,T,options};}
function biplaneAut(P){const {B}=P,V=Array.from({length:11},(_,i)=>i),aut=[],f=[],seen=Array(11).fill(false),members=B.map(s=>s.reduce((m,i)=>m|(1<<i),0)),masks=[];for(let k=0;k<=11;k++){const m=(1<<k)-1;masks[k]=members.map(x=>x&m).sort((a,b)=>a-b).join('/');}
function go(){const l=f.length,tag=members.map(x=>f.reduce((m,v,j)=>m|((x>>v&1)<<j),0)).sort((a,b)=>a-b).join('/');if(tag!==masks[l])return;if(l===11){aut.push(f.slice());return;}for(const j of V)if(!seen[j]){seen[j]=true;f.push(j);go();f.pop();seen[j]=false;}}go();return aut;}
function paGroups(P){const aut=biplaneAut(P),V=[0,1,2,3,4,5,6,7,8,9,10],id=aut.findIndex(p=>p.join()===V.join()),index=new Map(aut.map((s,i)=>[s.join(),i])),m=aut.map(s=>Uint16Array.from(aut,q=>index.get(s.map(x=>q[x]).join()))),inv=m.map(r=>r.indexOf(id));
 const generated=gs=>{const Q=[id],s=new Set(Q);for(let i=0;i<Q.length;i++)for(const g of gs){const a=m[Q[i]][g];if(!s.has(a)){s.add(a);Q.push(a);}}return Q.sort((a,b)=>a-b);};
 const ord=aut.map((g,i)=>generated([i]).length),reps=[],seen=new Set;function add(gs){const H=generated(gs),t=H.join();if(seen.has(t))return;for(let a=0;a<aut.length;a++)seen.add(H.map(g=>m[m[inv[a]][g]][a]).sort((i,j)=>i-j).join());reps.push({gen:gs,H});}
 add([]);for(let c=0;c<reps.length;c++){const t=reps[c];if(t.H.length>=60)continue;const skip=new Set(t.H);for(let g=0;g<aut.length;g++)if(!skip.has(g)){for(const a of t.H)for(const b of t.H)skip.add(m[m[a][g]][b]);add(t.gen.concat(g));}}
 return {aut,reps:reps.map(r=>({H:r.H,gen:r.gen,ords:r.gen.map(i=>ord[i])}))};}
function equivPencils(P,aut,H,cap=1e7){
 const {B,T,options}=P,tag=t=>{const s=[];return t.map(x=>{if(!s.includes(x))s.push(x);return s.indexOf(x);}).join('');},index=new Map(T.map((q,i)=>[tag(q),i])),key=new Map(B.map((r,i)=>[r.join(),i]));
 const F=H.map(g=>B.map(b=>{const q=b.map(x=>aut[g][x]),D=q.slice().sort((a,b)=>a-b),idx=key.get(D.join()),pos=D.map(x=>q.indexOf(x));return{idx,t:T.map(v=>index.get(tag(pos.map(k=>v[k]))))};})),vars=[],used=new Set;
 for(let j=0;j<11;j++){if(used.has(j))continue;const orbit=[...new Set(F.map(h=>h[j].idx))];orbit.forEach(x=>used.add(x));const opts=[];
 for(let i=0;i<T.length;i++){const w=Array(11).fill(-1);let ok=true;for(const h of F){const a=h[j].idx,t=h[j].t[i];if(w[a]>=0&&w[a]!==t){ok=false;break;}w[a]=t;}if(!ok)continue;let x=0,y=0;for(const b of orbit){x^=options[b][w[b]][0];y^=options[b][w[b]][1];}opts.push({w,x,y});}vars.push(opts);}
 vars.sort((a,b)=>a.length-b.length);const ways=vars.reduce((p,v)=>p*v.length,1),out=[],K=vars.length;if(ways>cap||ways===0)return {domains:vars.map(q=>q.length),ways,out,stop:ways>cap};
 const A=[],B2=[];let a=1,b=1;for(const o of vars.slice().reverse())if(a<=b){A.push(o);a*=o.length;}else{B2.push(o);b*=o.length;}
 const result=new Map,base=Array(11).fill(-1);function rec(V,i,x,y,keep){if(i===V.length){const k=(y>>>0)*4294967296+(x>>>0);
 const key=(y>>>0)+'/'+(x>>>0);if(keep){if(!result.has(key))result.set(key,[]);result.get(key).push(base.slice());}else for(const q of result.get(key)||[])out.push(base.map((v,j)=>v>=0?v:q[j]));return;}
 for(const o of V[i]){o.w.forEach((v,j)=>{if(v>=0)base[j]=v;});rec(V,i+1,x^o.x,y^o.y,keep);o.w.forEach((v,j)=>{if(v>=0)base[j]=-1;});}}
 rec(A,0,0,0,true);rec(B2,0,0,0,false);return {domains:vars.map(q=>q.length),ways,out,stop:false};}function f2(eqs,n){const hi=1n<<BigInt(n),p=Array(n).fill(0n),reduce=y=>{for(let i=n-1;i>=0;i--)if(p[i]&&(y>>BigInt(i)&1n))y^=p[i];return y;};for(let x of eqs){x=reduce(x);const z=x&(hi-1n);if(!z){if(x&hi)return null;continue;}p[z.toString(2).length-1]=x;}
function back(s){for(let i=0;i<n;i++)if(p[i]){let t=0;for(let v=s&p[i];v;v&=v-1n)t^=1;if(t)s|=1n<<BigInt(i);}return s&(hi-1n);}
return {point:back(hi),basis:p.flatMap((r,i)=>r?[]:[back(1n<<BigInt(i))])};}
function equivSigns(P,X,g){
 const {B,T}=P,one=1n<<66n,E=[],gauge=Array(33).fill(0n),ids=new Map(B.map((r,i)=>[r.join(),i]));
 for(let b=0;b<11;b++){const h=ids.get(B[b].map(i=>g[i]).sort((a,b)=>a-b).join());for(let i=0;i<6;i++){const j=B[h].indexOf(g[B[b][i]]),u=1n<<BigInt(6*b+i),v=1n<<BigInt(6*h+j);E.push(u^v);gauge[B[b][i]]^=u;for(let k=0;k<2;k++)if((T[X[b]][i]+1)>>k&1)gauge[11+2*b+k]^=u;}}
 for(let i=0;i<11;i++)for(let j=0;j<i;j++){const eq=[];for(let b=0;b<11;b++){const s=B[b].indexOf(i),t=B[b].indexOf(j);if(s>=0&&t>=0&&T[X[b]][s]===T[X[b]][t])eq.push(6*b+s,6*b+t);}if(eq.length===4)E.push(eq.reduce((m,h)=>m^(1n<<BigInt(h)),one));else if(eq.length)throw Error('parity');}
 const a=f2(E,66);if(!a)return null;const piv=Array(66).fill(0n),push=x=>{for(let i=65;i>=0;i--)if(x>>BigInt(i)&1n){if(piv[i])x^=piv[i];else{piv[i]=x;return true;}}return false;};gauge.forEach(push);const freedom=a.basis.filter(push),values=[a.point];for(const y of freedom)values.push(...values.map(v=>v^y));return {dim:a.basis.length,d:freedom.length,signs:values.map(String)};}
function fromSign(P,X,text){const x=BigInt(text),{B,T}=P,rows=B.flatMap((b,j)=>[0,1,2,3].map(w=>b.map((g,i)=>{const a=w&(T[X[j]][i]+1),d=(a&1)^(a>>1)^Number(x>>BigInt(6*j+i)&1n);return 2*g+d;})));const O=Array.from({length:22},()=>Array.from({length:22},()=>[]));for(const [k,r]of rows.entries())for(let i=0;i<6;i++)for(let j=0;j<i;j++)O[r[j]][r[i]].push(k);for(let j=0;j<22;j++)for(let i=0;i<j;i++)if(O[i][j].length!==((i>>1)===(j>>1)?0:3))throw Error('bad group pairs');return {rows,O};}function ternary(s){
 const {rows,O}=s,vcount=O.length,rowCount=rows.length,uf=Array.from({length:vcount+rowCount},(_,i)=>i),find=i=>uf[i]===i?i:uf[i]=find(uf[i]);let n=0;
 const vars=rows.map((r,h)=>{const v={};for(const i of r){const a=find(h),b=find(rowCount+i);if(a===b)v[i]=n++;else{uf[a]=b;v[i]=-1;}}return v;});if(n!==rows.reduce((a,r)=>a+r.length,0)-vcount-rowCount+1)throw Error('disconnected gauge');
 const p=Array(n).fill(null),fs=[];const add=(a,x,v)=>{if(x>=0)a[x]=(a[x]+v)%3;};
 const red=a=>{for(let i=n-1;i>=0;i--)if(a[i]&&p[i]){const k=3-a[i],h=p[i];for(let j=0;j<=i;j++)a[j]=(a[j]+k*h[j])%3;}return a;};
 for(let i=0;i<vcount;i++)for(let j=i+1;j<vcount;j++){if(!O[i][j].length)continue;const a=new Uint8Array(n),b=new Uint8Array(n);for(const [t,k]of O[i][j].entries()){add(a,vars[k][i],1);add(a,vars[k][j],2);if(t<2){add(b,vars[k][i],t?2:1);add(b,vars[k][j],t?1:2);}}
 red(a);let h=n-1;while(h>=0&&!a[h])h--;if(h>=0){if(a[h]===2)for(let i=0;i<=h;i++)a[i]=2*a[i]%3;p[h]=a;}fs.push(b);}
 const basis=p.flatMap((a,i)=>a?[]:[i]),forms=fs.map(red).map(r=>basis.map(i=>r[i]));return {d:basis.length,zero:forms.filter(r=>r.every(x=>!x)).length,forms,basis,p,vars};}

export {problem,biplaneAut,paGroups,equivSigns,fromSign,ternary};
if(import.meta.url===new URL(process.argv[1],'file:').href){
const P=problem(),a=paGroups(P),rows=[];
assert.equal(a.aut.length,660);
for(const n of [3,4,5,11]){
 const groups=a.reps.filter(q=>q.H.length===n);assert.equal(groups.length,1);const G=groups[0],Q=equivPencils(P,a.aut,G.H,10000000);assert(!Q.stop);
 let signed=0,passing=0,minimum=220;const dimensions={};
 for(const X of Q.out){const sig=equivSigns(P,X,a.aut[G.gen[0]]);if(!sig)continue;
 for(const h of sig.signs){signed++;const r=ternary(fromSign(P,X,h));if(!r.zero)passing++;minimum=Math.min(minimum,r.zero);dimensions[r.d]=(dimensions[r.d]||0)+1;}}
 rows.push({order:n,generators:G.gen.map(i=>a.aut[i]),domains:Q.domains,palettesTried:Q.ways,palettes:Q.out.length,signed,passing,minimumZeroForms:signed?minimum:null,dimensions});
}
assert.deepEqual(rows.map(q=>[q.order,q.palettes,q.signed,q.passing]),[[3,68,576,0],[4,0,0,0],[5,0,0,0],[11,5,10,0]]);
const toy=ternary({rows:[[0,1,2],[0,1,2],[0,1,2]],O:[[[],[0,1,2],[0,1,2]],[[],[],[0,1,2]],[[],[],[]]]});
let good=0;for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(toy.forms.every(f=>(i*f[0]+j*f[1])%3))good++;
assert.deepEqual([toy.d,toy.zero,good],[2,0,2]);console.log(JSON.stringify({rows,positiveTransversalDesign:{dimension:toy.d,assignments:good}}));
}


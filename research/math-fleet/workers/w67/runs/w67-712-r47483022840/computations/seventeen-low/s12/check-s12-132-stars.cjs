'use strict';
function enumerateBoundary(fedges,K){
const n=5,pc=Array.from({length:1024},(_,i)=>i.toString(2).replaceAll('0','').length),P=[],T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){P.push([i,j]);for(let k=j+1;k<n;k++)T.push([i,j,k]);}const ti=t=>T.findIndex(p=>p.every(x=>t.includes(x))),pi=t=>P.findIndex(p=>p.every(x=>t.includes(x)));let tv=T.map(t=>P.reduce((v,p,i)=>v|(p.every(x=>t.includes(x))?1<<i:0),0)),quad=Array.from({length:5},(_,i)=>T.reduce((v,t,j)=>v|(!t.includes(i)?1<<j:0),0));let perms=[];function iter(A,b){if(A.length)for(let i of A)iter(A.filter(w=>w!==i),[...b,i]);else perms.push(b);}iter([0,1,2,3,4],[]);const pm=perms.map(W=>{let pair=P.map(p=>1<<pi(p.map(i=>W[i]))),tri=T.map(p=>1<<ti(p.map(i=>W[i]))),a=new Uint16Array(1024),b=new Uint16Array(1024);for(let i=1;i<1024;i++){let j=31-Math.clz32(i&-i);a[i]=a[i&(i-1)]|pair[j];b[i]=b[i&(i-1)]|tri[j];}return[a,b];});
let crossed=new Uint8Array(1024),out=[];for(let f=0;f<1024;f++){if(pc[f]!==fedges||crossed[f]||quad.some(t=>(f&t)===t))continue;let stab=[];for(let i=0;i<120;i++){crossed[pm[i][1][f]]=1;if(pm[i][1][f]===f)stab.push(i);}let hole=Array.from({length:1024},(_,i)=>i).filter(h=>pc[h]<=K&&tv.every((p,k)=>!(f>>k&1)||Boolean(h&p)));let seen=new Set;for(let A of hole)for(let B of hole){if(A>B||pc[A]+pc[B]!==K||seen.has(A*1024+B))continue;out.push({f,A,B});for(let i of stab){let a=pm[i][0][A],b=pm[i][0][B];seen.add(Math.min(a,b)*1024+Math.max(a,b));}}}
return{out,P,T,tv};}
function states5(bound,P,tv,floor=0){const {f,A,B}=bound,pc=Array.from({length:1024},(_,n)=>n.toString(2).replaceAll('0','').length),is=Array.from({length:32},(_,x)=>P.reduce((m,[a,b],i)=>m|(((x>>a|x>>b)&1)?1<<i:0),0));let valid=[];for(let m=0;m<1024;m++)if(tv.every((t,k)=>!(f>>k&1)||(m&t)!==t))valid.push(m);let groups=Array.from({length:11},()=>[]);for(let x=0;x<32;x++)for(let y=0;y<32;y++)if(pc[x]+pc[y]<=3){let legal=(A|is[x])&(B|is[y]);for(let m of valid)if(pc[m]>=floor&&!(m&~legal))groups[pc[m]].push({A:x,B:y,m,h:pc[x]+pc[y]});}return groups;}
function listStateVectors(b,P,tv,J,delta,states5){const cap=P.map((_,i)=>8+((b.A>>i)&1)+((b.B>>i)&1)-tv.filter((p,j)=>((b.f>>j)&1)&&((p>>i)&1)).length);
const V=Array.from({length:5},(_,o)=>P.reduce((z,p,i)=>z+(p.includes(o)?((b.A>>i)&1)+((b.B>>i)&1):0),0));
const bound=V.map((v,o)=>v-12+P.reduce((z,p,i)=>z+(p.includes(o)?cap[i]:0),0));
let bounds=[12,J,...cap,...bound.map(v=>48-v),...bound.map(v=>24+v+delta)],nr=bounds.length;
let all=[];const data=states5(b,P,tv);
for(let k=0;k<data.length;k++)for(let s of data[k]){
let holes=Array.from({length:5},(_,o)=>((s.A>>o)&1)+((s.B>>o)&1));
let key=s.m*243+holes.reduce((a,z)=>3*a+z,0);

const bits=Array.from({length:10},(_,i)=>(s.m>>i)&1);
const d=holes.map((h,o)=>P.reduce((a,p,i)=>a+(p.includes(o)?bits[i]:0),0)-h);
const a=[1,s.h,...bits,...d.map(x=>4-x),...d.map(x=>2+x)];
all.push({...s,k,a});}
return{all,bounds};}
function scoreFunc(P,I=0,t=3){let pc=Array.from({length:32},(_,n)=>n.toString(2).replaceAll('0','').length),pairs=Array.from({length:32},(_,x)=>P.reduce((s,[a,b],i)=>s|((x>>a&1)&&(x>>b&1)?1<<i:0),0)),ind=Array.from({length:1024},(_,f)=>Array.from({length:32},(_,s)=>{let z=0;for(let x=s;;x=(x-1)&s){if(!(pairs[x]&f))z=Math.max(z,pc[x]);if(!x)break;}return z;}));return (u,v)=>{let d=ind[u.m&v.m];let z=Math.max(d[u.A|v.A],d[u.B|v.B]);if(I&&u.h<=2&&v.h<=2)z=Math.max(z,d[31]-t);return z;};}
function verifyBoundary(g,row,b,decimals=10000) {
 const delta=g.K-2-g.I-2*g.D,F2=68+2*g.K-g.I-g.D-3*g.F,F1=192-3*g.K+g.I+2*g.D+3*g.F;
 const {all,bounds}=listStateVectors(b.out[row.i],b.P,b.tv,38-g.K-g.I,delta,states5);
 const dot=(a,c)=>{if(a.length!==c.length)throw Error('bad dual dimension');let x=0;for(let i=0;i<a.length;i++)x+=a[i]*c[i];if(!Number.isSafeInteger(x))throw Error('integer overflow');return x;};
 const checkY=y=>{if(!Array.isArray(y)||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid dual weights');};
 checkY(row.primary_y);let price=dot(bounds,row.primary_y);const slack=price-F2*decimals,L=[],cap=bounds.concat([72-F2,36-(38-g.K-g.I),slack]);
 for(let s of all){let gap=dot(s.a,row.primary_y)-s.k*decimals;if(gap<0)throw Error('primary dual not feasible');if(gap>slack)continue;let a=s.a.concat([6-s.k,3-s.h,gap]);if(a.some((x,i)=>x>cap[i]))continue;L.push({...s,a});}
 if(slack<0){if(row.method!=='F2'||Math.floor(price/decimals)!==row.upper)throw Error('F2 certificate mismatch');return true;}
 if(!L.length){if(row.method!=='no_states')throw Error('empty-state mismatch');return true;}
 if(L.length!==row.n)throw Error('eligible state count mismatch');
 const W=scoreFunc(b.P,g.I,3),n=L.length,wt=new Uint8Array(n*n),mx=new Uint8Array(n),degreeCaps=new Uint8Array(n);
 for(let i=0;i<n;i++)for(let j=0;j<=i;j++){const w=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=w;mx[i]=Math.max(mx[i],w);mx[j]=Math.max(mx[j],w);}
 for(let i=0;i<n;i++)degreeCaps[i]=11*mx[i];
 for(let item of row.duals){const y=item.y;checkY(y);const costs=Float64Array.from(L,s=>dot(s.a,y)),total=dot(cap,y),order=Array.from({length:n},(_,i)=>i).sort((a,b)=>costs[a]-costs[b]);
 for(let i=0;i<n;i++){let d=-y[0];for(let j of order){if(mx[i]*decimals-costs[j]<=d)break;d=Math.max(d,decimals*wt[i*n+j]-costs[j]);}
 const top=Math.floor((total-costs[i]+11*d)/decimals);degreeCaps[i]=Math.max(0,Math.min(degreeCaps[i],top));}}
 checkY(row.final_dual);for(let i=0;i<n;i++)if(dot(L[i].a,row.final_dual)<degreeCaps[i]*decimals)throw Error('degree-sum dual not feasible');const upper=Math.floor((Math.floor(dot(cap,row.final_dual)/decimals)+6*g.I)/2);
 if(upper!==row.upper||F1!==row.F1||row.method!==(upper<F1?'star':'pending'))throw Error('final certificate mismatch');
 return upper<F1;
}
function replay(files){const data=files.map(x=>JSON.parse(require('node:fs').readFileSync(x,'utf8')));let total=0,clear=0;const hold=[],expected=new Set();for(let [F,K,D,I] of [[6,6,2,0],[7,7,2,0],[7,7,2,1],[7,8,3,0]]){let b=enumerateBoundary(F,K);for(let i=0;i<b.out.length;i++)if(states5(b.out[i],b.P,b.tv).findLastIndex(a=>a.length)===6)expected.add([F,K,D,I,i].join('/'));}
for(const g of data){if(g.schema!=='w67-s12-132-star-certificate-leaves-v1')throw Error('wrong cohort');const b=enumerateBoundary(g.F,g.K);for(const row of g.rows){const key=[g.F,g.K,g.D,g.I,row.i].join('/');if(!expected.delete(key))throw Error('repeated or unexpected row '+key);total++;if(verifyBoundary(g,row,b))clear++;else hold.push(key);}}
if(expected.size)throw Error('missing '+[...expected].join(','));return {total,clear,hold};}
if(require.main===module)console.log(JSON.stringify(replay(process.argv.slice(2)),null,2));

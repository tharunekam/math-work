'use strict';
const boundaryCache=new Map();
function enumerateBoundary(f,K){const key=f+":"+K;if(!boundaryCache.has(key))boundaryCache.set(key,buildBoundary(f,K));return boundaryCache.get(key);}
function buildBoundary(fedges,K){
const n=5,pc=Array.from({length:1024},(_,i)=>i.toString(2).replaceAll('0','').length),P=[],T=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){P.push([i,j]);for(let k=j+1;k<n;k++)T.push([i,j,k]);}const ti=t=>T.findIndex(p=>p.every(x=>t.includes(x))),pi=t=>P.findIndex(p=>p.every(x=>t.includes(x)));let tv=T.map(t=>P.reduce((v,p,i)=>v|(p.every(x=>t.includes(x))?1<<i:0),0)),quad=Array.from({length:5},(_,i)=>T.reduce((v,t,j)=>v|(!t.includes(i)?1<<j:0),0));let perms=[];function iter(A,b){if(A.length)for(let i of A)iter(A.filter(w=>w!==i),[...b,i]);else perms.push(b);}iter([0,1,2,3,4],[]);const pm=perms.map(W=>{let pair=P.map(p=>1<<pi(p.map(i=>W[i]))),tri=T.map(p=>1<<ti(p.map(i=>W[i]))),a=new Uint16Array(1024),b=new Uint16Array(1024);for(let i=1;i<1024;i++){let j=31-Math.clz32(i&-i);a[i]=a[i&(i-1)]|pair[j];b[i]=b[i&(i-1)]|tri[j];}return[a,b];});
let crossed=new Uint8Array(1024),out=[];for(let f=0;f<1024;f++){if(pc[f]!==fedges||crossed[f]||quad.some(t=>(f&t)===t))continue;let stab=[];for(let i=0;i<120;i++){crossed[pm[i][1][f]]=1;if(pm[i][1][f]===f)stab.push(i);}let hole=Array.from({length:1024},(_,i)=>i).filter(h=>pc[h]<=K&&tv.every((p,k)=>!(f>>k&1)||Boolean(h&p)));let seen=new Set;for(let A of hole)for(let B of hole){if(A>B||pc[A]+pc[B]!==K||seen.has(A*1024+B))continue;out.push({f,A,B});for(let i of stab){let a=pm[i][0][A],b=pm[i][0][B];seen.add(Math.min(a,b)*1024+Math.max(a,b));}}}
return{out,P,T,tv};}

function states5(bound,P,tv,floor=0){const {f,A,B}=bound,pc=Array.from({length:1024},(_,n)=>n.toString(2).replaceAll('0','').length),is=Array.from({length:32},(_,x)=>P.reduce((m,[a,b],i)=>m|(((x>>a|x>>b)&1)?1<<i:0),0));let valid=[];for(let m=0;m<1024;m++)if(tv.every((t,k)=>!(f>>k&1)||(m&t)!==t))valid.push(m);let groups=Array.from({length:11},()=>[]);for(let x=0;x<32;x++)for(let y=0;y<32;y++)if(pc[x]+pc[y]<=3){let legal=(A|is[x])&(B|is[y]);for(let m of valid)if(pc[m]>=floor&&!(m&~legal))groups[pc[m]].push({A:x,B:y,m,h:pc[x]+pc[y]});}return groups;}

function vectors(b,P,tv,g,states5){const J=38-g.K-g.I,delta=g.delta; const cap=P.map((_,i)=>8+((b.A>>i)&1)+((b.B>>i)&1)-tv.filter((p,j)=>((b.f>>j)&1)&&((p>>i)&1)).length);
const V=Array.from({length:5},(_,o)=>P.reduce((z,p,i)=>z+(p.includes(o)?((b.A>>i)&1)+((b.B>>i)&1):0),0));
const bound=V.map((v,o)=>v-12+P.reduce((z,p,i)=>z+(p.includes(o)?cap[i]:0),0));
const vanish=V.map((v,o)=>{let df=tv.filter((p,j)=>((b.f>>j)&1)&&P.some((pair,i)=>pair.includes(o)&&((p>>i)&1))).length;const smallest=38+df-v-delta;let t=0;for(let n=0;n<=12;n++)if(66-(n*(n-1))/2+g.I>=smallest)t=n;return t;});
let bounds=[12,J,...cap,...bound.map(v=>48-v),...bound.map(v=>24+v+delta),...vanish,2*g.I+delta];
let all=[];const data=states5(b,P,tv);
for(let k=0;k<data.length;k++)for(let s of data[k]){
let holes=Array.from({length:5},(_,o)=>((s.A>>o)&1)+((s.B>>o)&1));
let key=s.m*243+holes.reduce((a,z)=>3*a+z,0);

const bits=Array.from({length:10},(_,i)=>(s.m>>i)&1);
const d=holes.map((h,o)=>P.reduce((a,p,i)=>a+(p.includes(o)?bits[i]:0),0)-h);
const a=[1,s.h,...bits,...d.map(x=>4-x),...d.map(x=>2+x),...holes.map(z=>+(z===0)),Math.max(0,g.F0-130-k)];
all.push({...s,k,a});}
return{all,bounds};}

function scoreFunc(P,I=0,t=3){let pc=Array.from({length:32},(_,n)=>n.toString(2).replaceAll('0','').length),pairs=Array.from({length:32},(_,x)=>P.reduce((s,[a,b],i)=>s|((x>>a&1)&&(x>>b&1)?1<<i:0),0)),ind=Array.from({length:1024},(_,f)=>Array.from({length:32},(_,s)=>{let z=0;for(let x=s;;x=(x-1)&s){if(!(pairs[x]&f))z=Math.max(z,pc[x]);if(!x)break;}return z;}));return (u,v)=>{let d=ind[u.m&v.m];let z=Math.max(d[u.A|v.A],d[u.B|v.B]);if(I&&u.h<=2&&v.h<=2)z=Math.max(z,d[31]-t);return z;};}

function prof(F0){let rows=[];for(let K=0;K<=20;K++)for(let F=0;F<=7;F++)for(let I=0;I<=38-K;I++)for(let D=0;D<=10;D++){let ub=[0,3,5,7][Math.min(3,K>>1)];if(F>ub||F0!==134+K-D-F||2*D>K-2-I)continue;let Fo=192-3*K+I+2*D+3*F,Ft=68+2*K-I-D-3*F,Oo=80+K-3*F-Ft,Ro=K-2-I-2*D;if(Oo<0||Ro<0||Oo+Ro+D!==10)continue;rows.push({F0,F,K,D,I,F1:Fo,F2:Ft,delta:Ro});}return rows;}

function dualWithWitness(all,bounds,objective,scale=10000){let nr=bounds.length,n=all.length;const rows=bounds.map((v,i)=>Float64Array.from([...all.map(s=>s.a[i]),...bounds.map((_,j)=>+(i===j)),v]));const obj=Float64Array.from([...all.map(s=>-objective(s)),...bounds.map(()=>0),0]);let last=n+nr;let basis=bounds.map((_,i)=>n+i); for(let it=0;;it++){if(it>3000)throw Error('simplex iterations');let k=-1,mn=-1e-8;for(let c=0;c<last;c++)if(obj[c]<mn){k=c;mn=obj[c];}if(k<0)break;let r=-1,sm=Infinity;
for(let i=0;i<nr;i++)if(rows[i][k]>1e-8){let z=rows[i][last]/rows[i][k];if(z<sm-1e-9){sm=z;r=i;}}if(r<0)throw Error('unbounded');
basis[r]=k;const v=rows[r],d=v[k];for(let j=0;j<=last;j++)v[j]/=d;for(let row of [...rows,obj])if(row!==v){let z=row[k];if(Math.abs(z)>1e-12)for(let j=0;j<=last;j++)row[j]-=z*v[j];}}

let y=Array.from(obj.slice(n,last),q=>Math.max(0,Math.round(q*scale)));for(let s of all){let z=s.a.reduce((a,c,i)=>a+c*y[i],0);if(z<objective(s)*scale)y[0]+=objective(s)*scale-z;}if(y.some(z=>!Number.isSafeInteger(z)))throw Error("invalid dual");const positive=basis.map((z,i)=>[z,rows[i][last]]).filter(x=>x[0]<n&&x[1]>1e-7);return{positive,scale,y,top:y.reduce((a,z,i)=>a+z*bounds[i],0)};}

function primary(g,b,which,states5,vectors,dualWithWitness){
const xx=vectors(b.out[which],b.P,b.tv,g,states5),mx=Math.max(...xx.all.map(s=>s.k));
const uniq=new Map();for(let s of xx.all){if(s.a.some((v,i)=>v>xx.bounds[i]))continue;const key=s.a.join(',');if(!uniq.has(key))uniq.set(key,s);}
const choices=[...uniq.values()];
if(!choices.length)return {i:which,method:'empty',mx};
if(mx*12<g.F2)return {i:which,method:'max',mx,upper:12*mx};
const q=dualWithWitness(choices,xx.bounds,s=>s.k);return {i:which,method:'dual',top:q.top,scale:q.scale,y:q.y,mx};}

function rankStars(row,g,b,states5,vectors,dualWithWitness,scoreFunc,steps=32){
 const xx=vectors(b.out[row.i],b.P,b.tv,g,states5),F1=192-3*g.K+g.I+2*g.D+3*g.F;
 const slack=row.top-g.F2*row.scale;
 if(slack<0)return {method:'F2',upper:Math.floor(row.top/row.scale),goal:g.F2};
 let limit=xx.bounds.concat([12*row.mx-g.F2,36-(38-g.K-g.I),slack]),L=[];
 for(let s of xx.all){if(s.a.some((v,i)=>v>xx.bounds[i]))continue;let loss=s.a.reduce((a,z,i)=>a+z*row.y[i],0)-s.k*row.scale;if(loss<0)throw Error('invalid dual');if(loss>slack)continue;const a=s.a.concat([row.mx-s.k,3-s.h,loss]);if(a.some((v,i)=>v>limit[i]))continue;L.push({...s,a,id:L.length});}
 const W=scoreFunc(b.P,g.I,3),n=L.length;
 if(n===0)return {method:'no_states'};
 const wt=new Uint8Array(n*n),caps=new Uint8Array(n);for(let i=0;i<n;i++){let ma=0;for(let j=0;j<=i;j++){let z=W(L[i],L[j]);wt[i*n+j]=wt[j*n+i]=z;}}
 for(let i=0;i<n;i++){let ma=0;for(let j=0;j<n;j++)ma=Math.max(ma,wt[i*n+j]);caps[i]=11*ma;}
 const maxW=Uint8Array.from(caps,v=>v/11);const tried=new Set(),duals=[];
 for(let it=0;;it++){
  let whole=dualWithWitness(L,limit,s=>caps[s.id]),upper=Math.floor((Math.floor(whole.top/whole.scale)+6*g.I)/2);
  if(upper<F1||it===steps)return{method:upper<F1?'star':'pending',F1,upper,n,duals,final_dual:whole.y};
  let s=whole.positive.filter(p=>!tried.has(p[0])).sort((a,b)=>b[1]-a[1])[0];
  if(!s){let occ=[...L].filter(x=>!tried.has(x.id)).sort((a,b)=>caps[b.id]-caps[a.id]);if(!occ.length)return{method:'pending',F1,upper,n,duals,final_dual:whole.y};s=[occ[0].id,1];}
  let ix=s[0],z=L[ix],cap=limit.map((v,i)=>v-z.a[i]);tried.add(ix);const local=dualWithWitness(L,cap,s=>wt[ix*n+s.id]);
  let y=local.y,den=local.scale;
  duals.push({anchor:ix,y});
  let expenses=Float64Array.from(L,u=>u.a.reduce((a,v,i)=>a+v*y[i],0)),wholePrice=limit.reduce((a,v,i)=>a+v*y[i],0);
  if(!Number.isSafeInteger(wholePrice)||wholePrice>=2**30||expenses.some(e=>e<0))throw Error('integer range');
  const order=Array.from({length:n},(_,j)=>j).sort((a,b)=>expenses[a]-expenses[b]);for(let i=0;i<n;i++){let adj=-y[0];for(let k=0;k<n;k++){let j=order[k];if(maxW[i]*den-expenses[j]<=adj)break;adj=Math.max(adj,den*wt[i*n+j]-expenses[j]);}let z=Math.floor((wholePrice-expenses[i]+11*adj)/den);caps[i]=Math.max(0,Math.min(z,caps[i]));}
 }
}

function verifyBoundary(g,row,b,decimals=10000) {
 const F2=g.F2,F1=g.F1;
 const xx=vectors(b.out[row.i],b.P,b.tv,g,states5),bounds=xx.bounds;
 const maxLink=Math.max(...xx.all.map(s=>s.k));if(maxLink!==row.mx)throw Error('maximum mismatch');const all=xx.all.filter(s=>s.a.every((x,i)=>x<=bounds[i]));
 if(row.method==='empty'){if(all.length)throw Error('not empty');return true;}if(row.method==='max'){if(12*maxLink!==row.upper||row.upper>=F2)throw Error('invalid direct bound');return true;}
 const dot=(a,c)=>{if(a.length!==c.length)throw Error('bad dual dimension');let x=0;for(let i=0;i<a.length;i++)x+=a[i]*c[i];if(!Number.isSafeInteger(x))throw Error('integer overflow');return x;};
 const checkY=y=>{if(!Array.isArray(y)||y.some(x=>!Number.isSafeInteger(x)||x<0))throw Error('invalid dual weights');};
 checkY(row.primary_y);let price=dot(bounds,row.primary_y);const slack=price-F2*decimals,L=[],cap=bounds.concat([12*maxLink-F2,36-(38-g.K-g.I),slack]);
 for(let s of all){let gap=dot(s.a,row.primary_y)-s.k*decimals;if(gap<0)throw Error('primary dual not feasible');if(gap>slack)continue;let a=s.a.concat([maxLink-s.k,3-s.h,gap]);if(a.some((x,i)=>x>cap[i]))continue;L.push({...s,a});}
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
function discover(first,stop,steps=32) {
 let begin=0,rows=[],total=0;
 for(let g of prof(133)){let b=enumerateBoundary(g.F,g.K),end=begin+b.out.length;
 if(stop>begin&&first<end){let a=Math.max(0,first-begin),z=Math.min(b.out.length,stop-begin),results=[];
 for(let i=a;i<z;i++){let r=primary(g,b,i,states5,vectors,dualWithWitness);if(r.method==='dual'){let out=rankStars(r,g,b,states5,vectors,dualWithWitness,scoreFunc,steps);results.push({i:r.i,mx:r.mx,primary_y:r.y,...out});}else results.push(r);
 let last=results[results.length-1];verifyBoundary(g,last,b);}
 rows.push({schema:'w67-s12-133-star-certificate-v1',g,start:a,stop:z,rows:results});total+=z-a;}begin=end;}
 if(stop>begin||stop-first!==total)throw Error('unregistered range');return rows;}
if(require.main===module){const [first,stop,output,steps]=process.argv.slice(2);let f=Number(first),t=Number(stop),s=steps===undefined?32:Number(steps);if(!Number.isSafeInteger(f)||!Number.isSafeInteger(t)||f<0||t<=f||!Number.isSafeInteger(s)||s<0||!output)throw Error('usage: node discover.cjs FIRST STOP OUTPUT_DIRECTORY [MAX_ANCHORS]');const fs=require('node:fs'),path=require('node:path');fs.mkdirSync(output,{recursive:true});for(let start=f;start<t;start+=8){let end=Math.min(start+8,t);for(let p of discover(start,end,s)){const name='s12-133-f'+p.g.F+'-K'+p.g.K+'-I'+p.g.I+'-'+p.start+'-'+p.stop+'.json';const target=path.join(output,name),data=JSON.stringify(p)+'\n';if(fs.existsSync(target)){if(fs.readFileSync(target,'utf8')!==data)throw Error('inconsistent existing certificate '+name);}else{const tmp=target+'.'+process.pid+'.tmp';fs.writeFileSync(tmp,data);fs.renameSync(tmp,target);}}console.log(JSON.stringify({start,stop:end}));}}

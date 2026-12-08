function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function clauseXL(P,initial,cap=3){
 const m=x=>(x%7+7)%7,inv=[0,1,4,5,2,3,6],D=P[0][0].length-1,free=Array.from({length:D},(_,i)=>i).filter(i=>!initial[i]),dim=free.length;
 if(dim>54)return {bad:false,dim};let polis=[];
 function linear(t){let l=[];if(t[D])l.push([[],t[D]]);for(let f=0;f<dim;f++)if(t[free[f]])l.push([[f],t[free[f]]]);return l}
 for(const [a,b] of P){const A=linear(a),B=linear(b),s=new Map();for(let [pq,w]of A)for(let [qr,v]of B){const key=pq.concat(qr).sort((x,y)=>x-y).join(',');s.set(key,m((s.get(key)||0)+w*v))}const T=[...s].filter(x=>x[1]).map(([k,w])=>[k?k.split(',').map(Number):[],w]);if(T.length)polis.push(T)}
 const stats=[];
 for(let deg=2;deg<=cap;deg++){const ids=new Map([['',0]]),base=[],bs=[...Array(dim)].map((_,k)=>[k]),multipliers=[[]];if(deg>=3)multipliers.push(...bs);if(deg>=4)for(let i=0;i<dim;i++)for(let j=i;j<dim;j++)multipliers.push([i,j]);
 const rows=new Map();let rank=0,ops=0;const seen=new Set();
 for(const mono of multipliers)for(const pp of polis){
   let s=new Map();for(let [msg,c] of pp){const k=msg.concat(mono).sort((a,b)=>a-b).join(',');if(!ids.has(k))ids.set(k,ids.size);s.set(ids.get(k),c)}
   for(;;){let j=-1;for(const k of s.keys())if(k>j)j=k;if(j<0)break;if(j===0)return {bad:true,deg,dim,rank,ops};
     const a=s.get(j),row=rows.get(j);if(!row){const iv=inv[a];for(const [k,v] of s)s.set(k,m(iv*v));rows.set(j,s);rank++;break}
     ops+=row.size;for(const [k,v]of row){const t=m((s.get(k)||0)-a*v);if(t)s.set(k,t);else s.delete(k)}
   }
 }
 stats.push({deg,rank,ops,mons:ids.size})
 }
 return {bad:false,dim,stats}
}
function singletonQuad(C,B,limit=4000,deg=2){
 const F=field7(),c=C.length,mod=(x,n=7)=>(x%n+n)%n,list=Array.from({length:c},(_,i)=>i),ix=new Int8Array(49).fill(-1),A=[],iv7=[0,1,4,5,2,3,6],iv49=Array.from({length:49},(_,a)=>{for(let i=1;i<49;i++)if(a*i%49===1)return i;return 0});
 C.forEach((z,i)=>ix[z]=i);
 for(let t=0;t<c;t++)for(let j=t+1;j<c;j++)for(let i=j+1;i<c;i++){
 const p=C[i],q=C[j],v=F.sub(p,C[t]),u=F.sub(q,C[t]);if(B[F.norm(u)]!==1||B[F.norm(v)]!==1||!mod((u%7)*Math.floor(v/7)-(v%7)*Math.floor(u/7)))continue;
 const k=ix[F.add(p,u)];if(k<=t)continue; const row=new Uint8Array(c);row[t]=row[k]=1;row[i]=row[j]=48;row[0]=0;A.push(row)
 }
 const piv=[];for(let j=1;j<c;j++){let l=piv.length,r=l;while(r<A.length&&!(A[r][j]%7))r++;if(r===A.length)continue;
 [A[l],A[r]]=[A[r],A[l]];const k=iv49[A[l][j]];for(let v=1;v<c;v++)A[l][v]=A[l][v]*k%49;
 for(let i=0;i<A.length;i++)if(i!==l&&A[i][j]){const a=A[i][j];for(let v=1;v<c;v++)A[i][v]=mod(A[i][v]-a*A[l][v],49)}
 piv.push(j)}
 const free=list.filter(i=>i>0&&!piv.includes(i)),p=free.length,q=p*(p+1)/2,vars=Array.from({length:c},()=>new Uint8Array(p)),z=[];
 free.forEach((j,k)=>vars[j][k]=1);
 piv.forEach((j,i)=>free.forEach((v,k)=>vars[j][k]=mod(-A[i][v],49)));
 for(let i=0;i<p;i++)for(let j=0;j<=i;j++)z.push(F.dot(F.sub(C[free[i]],C[0]),F.sub(C[free[j]],C[0])));
 const lab=Array.from({length:7},()=>[]);for(let h=1;h<7;h++)if(B[h]<=2)for(let n=0;n<B[h];n++){lab[h].push(z.length);z.push(h)}
 const D=z.length,rows=Array(D),logs=[],clauses=[],seen=Array(7).fill(false);
 function red(t){for(let i=D-1;i>=0;i--)if(t[i]&&rows[i]){const k=t[i],s=rows[i];for(let j=0;j<=i;j++)if(s[j])t[j]=mod(t[j]-k*s[j]);t[D]=mod(t[D]-k*s[D])}let i=D-1;while(i>=0&&!t[i])i--;return i}
 function ins(s){const t=s.slice();let i=red(t);if(i<0)return !t[D];const k=iv7[t[i]];for(let j=0;j<=D;j++)t[j]=mod(t[j]*k);rows[i]=t;logs.push(i);return true}
 function undo(k){while(logs.length>k)rows[logs.pop()]=null}
 for(let u=0;u<c;u++)for(let v=0;v<u;v++){
  const h=F.norm(F.sub(C[u],C[v]));if(!lab[h].length)continue;
  const T=new Uint8Array(D+1);let l=0,cons=-h;
  for(let i=0;i<p;i++){let a=mod(vars[u][i]-vars[v][i],49);for(let j=0;j<=i;j++){let b=mod(vars[u][j]-vars[v][j],49),coef=(i===j?1:2)*a*b%49;cons+=coef*z[l];T[l++]=coef%7}}
  if(mod(cons))throw Error("residue misses");
  T[D]=mod(cons/7);const opt=lab[h].map(id=>{let s=T.slice();s[id]=6;return s});
  if(opt.length===1||!seen[h]){seen[h]=true;if(!ins(opt[0]))return {ok:false,p,D,kind:'forced'}}else clauses.push(opt);
 }
 let nodes=0,capped=false;
 function solve(P){if(++nodes>limit){capped=true;return true}const mark=logs.length;
 for(;;){let Q=[],change=false,score=1e9,pick;
 for(const [aa,bb] of P){const a=aa.slice(),b=bb.slice(),i=red(a),j=red(b);if(i<0&&!a[D]||j<0&&!b[D])continue;
 if(i<0&&j<0){undo(mark);return false}if(i<0||j<0){if(!ins(i<0?bb:aa))throw Error('unit');change=true;continue}
 Q.push([a,b]);let nz=0;for(let k=0;k<D;k++)if(a[k]||b[k])nz++;if(nz<score){score=nz;pick=[a,b]}}
 if(!Q.length){undo(mark);return true}if(change){P=Q;continue}
 if(D-logs.length<42&&deg>=2){const xl=clauseXL(Q,rows,deg);if(xl.bad){undo(mark);return false}}
 const k=logs.length;for(const t of pick){if(ins(t)&&solve(Q)){undo(mark);return true}undo(k)}undo(mark);return false}
 }
 return {ok:solve(clauses),capped,nodes,p,D}
}
const cases=[{"unsplit":[2,3,4,5],"sites":[0,1,48,47,46,39,30,29,31,23,37,20,18,10,7,21]},{"unsplit":[2,4,5,6],"sites":[0,1,48,47,46,45,43,42,36,35,34,30,26,19,17,39]},{"unsplit":[3,4,5,6],"sites":[0,1,48,47,46,45,43,42,22,10,37,31,34,15,13,2]}];
const out=cases.map(r=>{const B=[0,...[1,2,3,4,5,6].map(h=>r.unsplit.includes(h)?1:3)]; const verdict=singletonQuad(r.sites,B,1,0);if(verdict.ok||verdict.kind!=='forced')throw Error('unresolved');return {...r,verdict}});
console.log(JSON.stringify(out,null,2));

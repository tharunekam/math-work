// Exact finite audit; no external dependencies.
function audit(){
let seed=0x8746bcaf;
const rnd=n=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n};
const ok=(b,m)=>{if(!b)throw Error(m)};
const choose3=k=>k*(k-1)*(k-2)/6;
const stat={cases:0,rankChecks:0,switchChecks:0,factorChecks:0,cubes:0,independentCubes:0,homogeneousCubes:0,partitionBounds:0,rankBoundChecks:0,robustChecks:0,positiveRobustChecks:0,variableSignCases:0};
const rank=rows=>{let piv=new Map;for(let x of rows){while(x){let i=x.toString(2).length-1;if(piv.has(i))x^=piv.get(i);else{piv.set(i,x);break}}}return piv.size};
const rows=g=>g.map(row=>row.reduce((v,x,i)=>v|(BigInt(x)<<BigInt(i)),0n));
const sym=(a,b,l)=>{let c=0;for(let i=0;i<l;i++)c^=(((a>>i)&1)*((b>>(i+l))&1))^(((b>>i)&1)*((a>>(i+l))&1));return c};
const subsets=(N,k,fn)=>{const a=[];function rec(i){if(a.length===k){fn(a);return}for(let j=i;j<=N-(k-a.length);j++){a.push(j);rec(j+1);a.pop()}}rec(0)};
// Independently factor arbitrary normalized alternating matrices by symplectic pivots.
for(let trial=0;trial<100;trial++){
 const N=4+rnd(21),a=Array.from({length:N},()=>Array(N).fill(0));
 for(let i=1;i<N;i++)for(let j=i+1;j<N;j++)a[i][j]=a[j][i]=rnd(2);
 const residual=a.map(row=>row.slice()),pairs=[];
 while(true){let p=-1,q=-1;for(let i=0;i<N&&p<0;i++)for(let j=i+1;j<N;j++)if(residual[i][j]){p=i;q=j;break}
 if(p<0)break;
 const u=residual.map(row=>row[q]),v=residual.map(row=>row[p]);pairs.push([u,v]);
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)residual[i][j]^=(u[i]&v[j])^(v[i]&u[j]);
 ok(residual[p].every(x=>!x)&&residual[q].every(x=>!x),"pivot annihilation");
 }
 ok(2*pairs.length===rank(rows(a)),"symplectic rank factor");
 for(let i=0;i<N;i++)for(let j=0;j<N;j++){ok(pairs.reduce((z,[u,v])=>z^(u[i]&v[j])^(v[i]&u[j]),0)===a[i][j],"factor reconstruction");stat.factorChecks++;}
}
for(let trial=0;trial<64;trial++){
const m=trial<40?3:4,N=1<<m,d=trial%3===0?2:3,s=1<<d,l=trial%4,mask=(1<<l)-1,M=1<<l;
const phi=Array.from({length:N},(_,i)=>i===0?0:rnd(1<<(2*l)));
const f=phi.map(x=>x&mask),g=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>sym(phi[i],phi[j],l)));
const rr=rank(rows(g));ok(rr<=2*l&&rr%2===0,"alternating rank");stat.rankChecks++;
const sw=Array.from({length:N},()=>rnd(2)),q=g.map((row,i)=>row.map((v,j)=>v^sw[i]^sw[j]));
for(let b=0;b<N;b++){const norm=q.map((row,i)=>row.reduce((v,x,j)=>v|(BigInt(x^q[b][i]^q[b][j])<<BigInt(j)),0n));ok(rank(norm)===rr,"base-invariant normalized rank");stat.switchChecks++}
const variable=trial%2===1,cs=Array.from({length:M},()=>variable?rnd(2):0);
if(variable){stat.variableSignCases++;for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)if(f[a]===f[b]){q[a][b]^=cs[f[a]];q[b][a]^=cs[f[a]];}}
const t=new Map;for(let a=1;a<N;a++)for(let b=a+1;b<N;b++){const key=[a,b,a^b].sort((x,y)=>x-y).join(",");if(!t.has(key))t.set(key,rnd(2))}
const sign=(a,b,c)=>t.get([a^b,a^c,b^c].sort((x,y)=>x-y).join(","));
const compat=a=>{for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let h=j+1;h<a.length;h++)for(let u=h+1;u<a.length;u++)if(sign(a[i],a[j],a[h])^sign(a[i],a[j],a[u])^sign(a[i],a[h],a[u])^sign(a[j],a[h],a[u]))return false;return true};
let k=4;for(;k<=N;k++){let any=false;subsets(N,k,a=>{if(!any&&compat(a))any=true});if(!any)break;}
const noisy=q.map(row=>row.slice());let err=0;
for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)if(l!==0&&trial%5!==0&&rnd(16)===0){noisy[a][b]^=1;noisy[b][a]^=1;err++}
let planes=0,survive=0;for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)for(let c=b+1;c<N;c++){const e=a^b^c;if(e<=c)continue;planes++;const v=sign(a,b,c),tri=(i,j,h)=>noisy[i][j]^noisy[i][h]^noisy[j][h];if(tri(a,b,c)===v&&tri(a,b,e)===v&&tri(a,c,e)===v&&tri(b,c,e)===v)survive++;}
let total=0,ind=0,mono=0,good=0;
function walk(span,depth){if(depth===d){const independent=new Set(span).size===s;for(let a=0;a<N;a++){total++;if(independent)ind++;if(span.every(x=>f[a^x]===f[a])){mono++;if(independent){good++;const vs=span.map(x=>a^x);for(let j=1;j<vs.length;j++)for(let h=j+1;h<vs.length;h++)ok((q[vs[0]][vs[j]]^q[vs[j]][vs[h]]^q[vs[h]][vs[0]])===cs[f[a]],"homogeneous triangle parity");}}}return;}for(let u=0;u<N;u++)walk(span.concat(span.map(v=>v^u)),depth+1)}
walk([0],0);
let predicted=N;for(let i=0;i<d;i++)predicted*=N-(1<<i);
ok(ind===predicted,"independent count");const MP=BigInt(M)**BigInt(s-1);
ok(BigInt(mono)*MP>=BigInt(total),"partition cube bound");
ok(BigInt(good)*MP>=BigInt(total)-BigInt(total-ind)*MP,"nondegenerate cube bound");
stat.cases++;stat.cubes+=total;stat.independentCubes+=ind;stat.homogeneousCubes+=good;stat.partitionBounds++;
if(k<=s){const C=BigInt(choose3(k)),den=BigInt(N*(N-1)/2),flatEdges=BigInt(s*(s-1)/2);
const lower=BigInt(total)-BigInt(total-ind)*MP;
const lhs=BigInt(survive)*C*BigInt(ind)*MP*den;
const rhs=BigInt(planes)*(lower*den-flatEdges*BigInt(err)*BigInt(ind)*MP);
ok(lhs>=rhs,"robust flat bound");
const rhs2=BigInt(planes)*(lower*den-6n*BigInt(err)*BigInt(ind)*MP*C);
ok(lhs>=rhs2,"robust plane bound");
stat.robustChecks++;if(rhs>0n||rhs2>0n)stat.positiveRobustChecks++;
if(err===0){ok(survive>0||BigInt(N)<=BigInt(s-1)*MP,"partition obstruction");stat.rankBoundChecks++;}
}
}
return stat;
}
console.log(JSON.stringify(audit()));

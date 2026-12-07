import {readFileSync} from 'node:fs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),'utf8')),J=read('../finite-razborov/verified-jin.json').data,hard=[417,834,676,360,720],ck=(v,s)=>{if(!v)throw Error(s);};
const legal=Array.from({length:2048},(_,m)=>m).filter(m=>J.R.every((r,j)=>!(m>>j&1)||!(r&m))),max=legal.filter(m=>J.R.every((r,i)=>(m>>i&1)||(r&m)));
const labels=[...J.R,...hard];ck(max.length===16&&labels.every(m=>max.includes(m))&&new Set(labels).size===16,'wrong maximal signatures');
const A=labels.map(r=>labels.reduce((a,s,j)=>a|(+((r&s)===0)<<j),0)),n=A.length,pop=m=>{let k=0;for(;m;m&=m-1)k++;return k;};
ck(A.reduce((s,m)=>s+pop(m),0)===80&&A.every((m,i)=>!(m>>i&1)&&A.every((r,j)=>!(m>>j&1)||!(m&r))),'wrong triangle-free graph');
function vega(d){const c=3*d-1,n=c+8;const A=Array(n).fill(0);function add(i,j){A[i]|=1<<j;A[j]|=1<<i;}for(let i=0;i<c;i++){for(let j=i+1;j<c;j++)if(j-i>=d&&j-i<=2*d-1)add(i,j);const p=Math.floor(i/d);add(i,c+p);add(i,c+p+3);}for(let k=0;k<6;k++){add(c+k,c+(k+1)%6);add(c+k,c+6+k%2);}add(c+6,c+7);return A;}
function hom(A,B,source=(1<<A.length)-1,target=(1<<B.length)-1){
 const n=A.length,m=B.length,U=Array.from({length:n},(_,i)=>i).filter(i=>source>>i&1),pop=x=>{let s=0;for(;x;x&=x-1)s++;return s;},bit=x=>31-Math.clz32(x&-x),D=A.map((_,i)=>source>>i&1?target:0);let nodes=0;
 function go(d){nodes++;let changed=true;while(changed){changed=false;for(const u of U){let keep=d[u];for(let j=d[u];j;j&=j-1){let v=bit(j);for(let a=A[u]&source;a;a&=a-1)if(!(B[v]&d[bit(a)])){keep&=~(1<<v);break;}}if(!keep)return null;if(keep!==d[u]){d[u]=keep;changed=true;}}}
 let sel=-1,size=Infinity,deg=-1;for(const u of U){const k=pop(d[u]),degree=pop(A[u]&source);if(k>1&&(k<size||(k===size&&degree>deg))){sel=u;size=k;deg=degree;}}if(sel<0)return d.map(x=>x?bit(x):-1);
 let choices=[];for(let l=d[sel];l;l&=l-1){const v=bit(l),s=U.filter(x=>A[sel]>>x&1).reduce((s,x)=>s+pop(d[x]&B[v]),0);choices.push([v,s]);}choices.sort((a,b)=>b[1]-a[1]);for(const [v] of choices){const t=d.slice();t[sel]=1<<v;const ans=go(t);if(ans)return ans;}return null;}
 const f=go(D);if(f&&U.some(i=>!(target>>f[i]&1)||U.some(j=>(A[i]>>j&1)&&!(B[f[i]]>>f[j]&1))))throw Error('false homo');return {f,nodes};}
const Vega2=vega(2),Vega3=vega(3),classify=read('maps.json');
ck(classify.length===32,'missing support patterns');const counts={Vega13:0,opposite:0,consecutive:0,outside:0};
for(const [h,z] of classify.entries()){
 ck(h===z.h,'pattern index');const U=2047|(h<<11),f2=hom(A,Vega2,U,8191),m5=hom(A,Vega3,U,32731),m7=hom(A,Vega3,U,65499),name=f2.f?'Vega13':m5.f?'opposite':m7.f?'consecutive':'outside';ck(z.name===name,'incorrect class');
 if(z.map){const G=name==='Vega13'?Vega2:Vega3,T=name==='Vega13'?8191:name==='opposite'?32731:65499,F=z.map;
 ck(F.length===16&&A.every((_,i)=>!(U>>i&1)||Number.isInteger(F[i])&&F[i]>=0&&F[i]<G.length&&(T>>F[i]&1)),'wrong target');
 ck(A.every((r,i)=>!(U>>i&1)||A.every((s,j)=>!(U>>j&1)||!(r>>j&1)||(G[F[i]]>>F[j]&1))),'lost physical edge');
 if(name!=='Vega13'){const S=A.map((_,i)=>i).filter(i=>U>>i&1);ck(new Set(S.map(i=>F[i])).size===pop(T)&&S.length===pop(T)&&S.every(i=>S.every(j=>(A[i]>>j&1)===(G[F[i]]>>F[j]&1))),'isomorphism required');}}
 else{ck(name==='outside','missing map');for(let d=2;d<=7;d++){const G=vega(d);ck(!hom(A,G,U,2**G.length-1).f,'positive map to a Vega graph');}}
 counts[name]++;
}
ck(counts.Vega13===11&&counts.opposite===5&&counts.consecutive===5&&counts.outside===11,'classification mismatch');
console.log(JSON.stringify({legal:legal.length,maximal:labels.length,edges:40,counts}));
export {A,labels};

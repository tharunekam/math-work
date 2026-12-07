export function replay(){let orientations=0,deletions=0;
for(const [na,nb]of [[2,2],[2,3],[3,3],[3,4]])for(let bits=0;bits<2**(na*nb);bits++)for(let seed=0;seed<3;seed++){
 const n=na+nb,t=5,I=Array.from({length:n},(_,i)=>i),A=I.slice(0,na),B=I.slice(na),p=I.map(i=>1+(7*seed+3*i*i+seed*i)%5),edge=(i,j)=>i<na&&j>=na?!!(bits>>(i*nb+j-na)&1):j<na&&i>=na?!edge(j,i):false;
 const out=I.map(i=>I.filter(j=>edge(i,j))),sum=x=>x.reduce((a,b)=>a+b,0),U=out.map(s=>sum(s.map(j=>p[j]))),r=U.map(u=>Math.max(0,t-u)),e=U.map(u=>Math.max(0,u-t)),F=new Map();
 for(let i=0;i<na;i++)for(let j=i+1;j<na;j++)for(let b=na;b<n;b++)for(let c=b+1;c<n;c++)if(edge(i,b)===edge(j,c)&&edge(i,c)===edge(j,b)&&edge(i,b)!==edge(i,c)){let face=[i,j,b,c];face.splice((i+3*j+b+5*c+seed)%4,1);F.set(face.join(),face);}
 const faces=[...F.values()],prod=x=>x.reduce((a,b)=>a*b,1),g=I.map(i=>sum(faces.filter(f=>f.includes(i)).map(f=>prod(f.filter(j=>j!==i).map(j=>p[j]))))),inc=I.map(i=>sum(I.filter(j=>edge(j,i)).map(j=>p[j]*r[j]))),der=I.map(i=>3*r[i]**2-6*inc[i]+8*g[i]);
 const score=m=>3*sum(I.filter(i=>!(m>>i&1)).map(i=>p[i]*Math.max(0,t-sum(out[i].filter(j=>!(m>>j&1)).map(j=>p[j])))**2))+8*sum(faces.filter(f=>f.every(j=>!(m>>j&1))).map(f=>prod(f.map(j=>p[j]))));
 const P=score(0),V=[];for(const side of [A,B])for(let mask=1;mask<1<<side.length;mask++){const S=side.filter((i,j)=>mask>>j&1),opp=side===A?B:A,m=S.reduce((x,i)=>x|1<<i,0),delta=score(m)-P+sum(S.map(i=>p[i]*der[i]));
 const val=3*sum(opp.map(b=>p[b]*Math.max(0,sum(S.filter(i=>edge(b,i)).map(i=>p[i]))-e[b])**2))+8*sum(faces.filter(f=>f.filter(i=>m>>i&1).length===2).map(f=>prod(f.map(i=>p[i]))));if(delta!==val)throw Error("deletion identity");if(S.length===1)V[S[0]]=delta;deletions++;}
 const v=sum(V.map((x,i)=>x*(60/p[i]))),base=180*sum(I.map(i=>p[i]*U[i])),clip=180*sum(I.map(i=>p[i]*U[i]*Math.max(t-e[i],0)**2)),mass=180*sum(I.map(i=>p[i]*(t-r[i]-Math.min(t,e[i]))));
 if(v>base||t*t*v>clip||clip>t*t*mass)throw Error("summed budgets");orientations++;}return {orientations,deletions};}
if(import.meta.url===new URL("file:"+process.argv[1]).href)console.log(JSON.stringify(replay()));
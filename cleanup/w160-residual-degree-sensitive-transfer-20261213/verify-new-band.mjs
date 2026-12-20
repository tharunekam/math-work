import {readFileSync} from 'node:fs';
function band(pair,sel,origins,graph,lo,hi) {
 const sum=a=>a.reduce((x,y)=>x+y,0n),ck=(x,m)=>{if(!x)throw Error(m)};
 const rows=[...pair.matchAll(/⟨(\d+), #\[(.*?)\], #\[(.*?)\]⟩/g)].map(([_,n,a,b])=>({n:BigInt(n),v:[a,b].map(z=>z.split(",").map(BigInt))}));
 const singles=[...sel.matchAll(/⟨(\d+), #\[([0-9, ]+)\]⟩/g)].map(([_,n,a])=>({n:BigInt(n),v:a.split(",").map(BigInt)}));
 ck(rows.length===524&&singles.length===485&&origins.length===524&&graph.edges.length===41,"shape");
 const H=rows.map(({n,v},i)=>[{n,v:v[0]},{n,v:v[1]},singles[97*origins[i][1]+origins[i][2]]]);
 const slack=(a,b)=>a.n*b.n-25n*sum(graph.edges.map(([i,j])=>a.v[i]*b.v[j]+a.v[j]*b.v[i]));
 const cache=new Map();
 function m(i,j,a,b){let k=((i*524+j)*3+a)*3+b;if(!cache.has(k))cache.set(k,slack(H[i][a],H[j][b]));return cache.get(k)}
 function cop(M){for(let i=0;i<3;i++)if(M[i][i]<0n)return false;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(M[i][j]<0n&&M[i][j]**2n>M[i][i]*M[j][j])return false;for(let i=0;i<3;i++){let j=(i+1)%3,k=(i+2)%3;if(M[i][j]<0n&&M[i][k]<0n){let a=M[i][i],p=-M[i][j],q=-M[i][k],P=a*M[j][j]-p*p,Q=a*M[k][k]-q*q,T=p*q-a*M[j][k];return T<=0n||T*T<=P*Q}}return true}
 let total=0,single=0,paired=0;const undecided=[];
 for(let j=lo;j<=hi;j++)for(let k=j+1;k<524;k++){total++;let ids=[0,j,k],hit=false;for(let a=0;a<3&&!hit;a++)for(let b=0;b<3&&!hit;b++)for(let c=0;c<3&&!hit;c++){let q=[a,b,c];hit=cop(ids.map((i,x)=>ids.map((j,y)=>m(i,j,q[x],q[y]))))}if(hit){single++;continue}
 for(let a=0;a<2&&!hit;a++)for(let b=0;b<2&&!hit;b++){let q=[0,a,b];hit=cop(ids.map((i,x)=>ids.map((j,y)=>m(i,j,q[x],q[y])+m(i,j,1-q[x],1-q[y]))))}if(hit){paired++;continue}undecided.push(ids)}
 return {lo,hi,total,single,paired,undecided};
}
const [p,s,o,g]=process.argv.slice(2,6).map(x=>readFileSync(x,'utf8')); console.log(JSON.stringify(band(p,s,JSON.parse(o),JSON.parse(g),Number(process.argv[6]??21),Number(process.argv[7]??22)),null,2));

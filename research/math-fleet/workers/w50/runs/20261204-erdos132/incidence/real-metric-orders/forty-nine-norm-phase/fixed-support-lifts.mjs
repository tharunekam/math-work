import {field7} from './nineteen-line-projections.mjs';

// Anchor an actual singleton-bank edge. Every true configuration projects either
// to the ordinary first digit modulo 49, or to a nonzero earlier tangent.
export function fixedLift(sites,b,limit=300000){
 const F=field7(),hs=[1,2,3,4,5,6],n=sites.length,mod=F.mod,iv=[0,1,4,5,2,3,6];let p=-1,pin=-1;
 for(let j=0;j<n&&p<0;j++)for(let i=j+1;i<n;i++)if(b[F.norm(F.sub(sites[i],sites[j]))]===1){p=j;pin=i;break;}
 if(pin<0)throw Error('missing anchored singleton');
 const t=F.sub(sites[pin],sites[p]),a=F.inv(t),hpin=F.norm(t),S=[sites[p],sites[pin],...sites.filter((_,i)=>i!==p&&i!==pin)].map(x=>F.mul(F.sub(x,sites[p]),a));
 const B=[0,...hs.map(h=>b[h*hpin%7])],D=2*(n-2),row=Array(D),edges=Array.from({length:7},()=>[]),ix=new Map(S.map((v,i)=>[v,i]));let bad=false;
 const append=(r,i,x,y)=>{if(i>1){r[2*i-4]=mod(r[2*i-4]+x);r[2*i-3]=mod(r[2*i-3]+y);}};
 function reduce(v){for(let i=D-1;i>=0;i--)if(v[i]&&row[i]){const c=v[i],w=row[i];for(let k=0;k<=D;k++)v[k]=mod(v[k]-c*w[k]);}return v;}
 function insert(v){reduce(v);for(let i=D-1;i>=0;i--)if(v[i]){const k=iv[v[i]];for(let j=0;j<=D;j++)v[j]=v[j]*k%7;row[i]=v;return;}bad||=!!v[D];}
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const dx=F.x(S[i])-F.x(S[j]),dy=F.y(S[i])-F.y(S[j]),norm=dx*dx+dy*dy,h=mod(norm),v=new Uint8Array(D+1);append(v,i,2*dx,2*dy);append(v,j,-2*dx,-2*dy);v[D]=mod((norm-h)/7);edges[h].push(v);}
 for(const h of hs)if(B[h]===1){const [ref,...rest]=edges[h];for(const v of rest)insert(v.map((x,k)=>mod(x-ref[k])));}
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){const u=F.sub(S[j],S[i]),v=F.sub(S[k],S[i]);if(B[F.norm(u)]!==1||B[F.norm(v)]!==1||!mod(F.x(u)*F.y(v)-F.y(u)*F.x(v)))continue;
 const l=ix.get(F.add(S[j],v));if(l===undefined||l<=i)continue;
 for(let s=0;s<2;s++){const x=new Uint8Array(D+1),c=s?F.y:F.x;for(const [t,sg]of [[i,1],[l,1],[j,-1],[k,-1]])if(t>1)x[2*t-4+s]=mod(sg);x[D]=mod((c(S[i])+c(S[l])-c(S[j])-c(S[k]))/7);insert(x);}
 }
 const cols=Array.from({length:D},(_,i)=>i).filter(i=>!row[i]),dim=cols.length;
 for(const h of hs)for(const r of edges[h])reduce(r);
 const results=[];for(const mode of ['ring','tangent']){
 if(mode==='ring'&&bad){results.push({mode,ok:false,nodes:0});continue;}
 const groups=Array.from({length:dim+1},()=>[]);for(const h of hs)if(B[h]>1){const patterns=new Set();
 for(const r of edges[h]){const v=cols.map(c=>r[c]),k=mode==='ring'?r[D]:0,code=v.join(',')+':'+k;if(patterns.has(code))continue;patterns.add(code);let d=v.length;while(d&&!v[d-1])d--;groups[d].push({h,v:v.slice(0,d),k});}}
 const vars=Array(dim).fill(0),hits=[],counts=new Uint8Array(7),palette=Array.from({length:7},()=>new Uint16Array(7));let nodes=0,cap=false;
 function dfs(d,moving){if(++nodes>limit){cap=true;return true;}const mark=hits.length;for(const {h,v,k} of groups[d]){
 let t=k;for(let i=0;i<d;i++)t+=vars[i]*v[i];t%=7;hits.push([h,t]);if(!palette[h][t]++)counts[h]++;if(counts[h]>B[h]){undo();return false;}}
 if(d===dim){const ok=mode==='ring'||moving;undo();return ok;}
 for(let s=0;s<7;s++){vars[d]=s;if(dfs(d+1,moving||s!==0)){undo();return true;}}undo();return false;
 function undo(){while(hits.length>mark){const [h,v]=hits.pop();if(!--palette[h][v])counts[h]--;}}
 }const ok=dfs(0,false);results.push({mode,ok,nodes,cap});}
 return {dim,results};
}

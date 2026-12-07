import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
function c22Matrices(){const types=[];function gen(i,v,s,p,lo){if(i===6){if(s===12&&p===10)types.push(v.slice());return;}for(let k=lo;k<=5;k++)if(s+k<=12&&p+k*(k-1)/2<=10){v.push(k);gen(i+1,v,s+k,p+k*(k-1)/2,k);v.pop();}}gen(0,[],0,0,0);const L=new Map,raw=0,perm=(r)=>r.length?r.flatMap((x,i)=>i&&r[i-1]===x?[]:perm(r.filter((_,j)=>j!==i)).map(v=>[x,...v])):[[]],g=perm([0,1,2]);for(const a of types)for(const t of types)for(const b of perm(t)){const c=a.map((x,i)=>6-x-b[i]);if(!types.some(v=>v.join(',')===c.slice().sort((x,y)=>x-y).join(',')))continue;if(a.reduce((s,x,i)=>s+x*b[i],0)!==20)continue;const rows=a.map((x,i)=>[x,b[i],c[i]]),k=g.map(f=>rows.map(v=>f.map(j=>v[j]).join('')).sort().join('/')).sort()[0];if(!L.has(k))L.set(k,k.split('/').map(v=>[...v].map(Number)));}return{types,matrices:[...L.values()]};}

function layer22Cells(){const out=[[[[],0]],[[[0],0]],[],[],[]];for(let t=2;t<=4;t++){let p=[],seen=new Set;function f(i){if(p.length===t){const k=p.map(a=>p.map(x=>(x-a+22)%22).sort((a,b)=>a-b).map(x=>x.toString(22)).join('')).sort()[0];if(seen.has(k))return;seen.add(k);let q=[...k].map(x=>parseInt(x,22)),m=0;for(let j=0;j<t;j++)for(let h=0;h<j;h++){let d=q[j]-q[h];d=Math.min(d,22-d);if(d===11||m>>d&1)return;m|=1<<d;}out[t].push([q,m]);return;}for(let k=i;k<=22-(t-p.length);k++){p.push(k);f(k+1);p.pop();}}f(0);}return out;}

function c22Shapes(col,base){const out=[],ord=[0,1,2,3,4,5].sort((i,j)=>col[j]-col[i]),v=Array(6);function f(k,m){if(k===6){if(m===2046)out.push(v.slice());return;}let r=ord[k];for(let i=0;i<base[col[r]].length;i++){const [q,b]=base[col[r]][i];if(m&b)continue;v[r]=i;f(k+1,m|b);}}f(0,0);return out;}

function c22CanonicalA(M,base,profiles){const units=[1,3,5,7,9,13,15,17,19,21],look=base.map(row=>new Map(row.map(([q],i)=>[q.map(x=>x.toString(22)).join(''),i])));function moved(n,q,g){if(!n)return 0;const p=q.map(x=>x*g%22);const k=p.map(x=>p.map(y=>(y+22-x)%22).sort((a,b)=>a-b).map(u=>u.toString(22)).join('')).sort()[0];return look[n].get(k);}const maps=units.map(g=>base.map((u,n)=>u.map(([q])=>moved(n,q,g))));const seen=new Set,out=[];for(let i=0;i<profiles.length;i++){const q=profiles[i],k=q.join(',');if(seen.has(k))continue;out.push(i);for(const map of maps)seen.add(q.map((v,r)=>map[M[r]][v]).join(','));}return out;}

function c22Executor(M,base,P,ord=[0,1,2]){
 const cache=new Map,all=(1<<22)-1,target=all^2049;
 function tile(a,b,u,v){const key=((a*5+b)*100+u)*100+v;if(cache.has(key))return cache.get(key);
   const [s,x]=base[a][u],[t,y]=base[b][v];if(x&y){cache.set(key,null);return null;}
   let m=0;for(const i of s)for(const j of t)m|=1<<((j-i+22)%22);
   const options=[];for(let h=0;h<22;h++){if(!(m&2049))options.push([h,m]);m=((m<<1)&all)|(m>>>21);}
   cache.set(key,options.length?options:null);return cache.get(key);
 }
 const pairFilters=new Map;
 function getPair(i,j,I,J,mode=0,fn=null,fixed=null){
   const rows=[],S=P[i][I],T=P[j][J];
   for(let r=0;r<6;r++)if(M[r][i]&&M[r][j]){const op=tile(M[r][i],M[r][j],S[r],T[r]);if(!op)return false;
     const off=fixed?.[r];let z=op;if(off>=0)z=op.filter(o=>o[0]===off);
     if(!z.length)return false;rows.push([r,z,M[r][i]*M[r][j]]);
   }
   rows.sort((a,b)=>a[1].length-b[1].length||b[2]-a[2]||a[0]-b[0]);
   const d=Array(6).fill(-1);let found=false;
   function rec(k,mask){if(k===rows.length){if(mask!==target)throw Error('pair count');found=true;return mode===0||!!fn?.(d.slice());}
     const [r,options]=rows[k];for(const [h,z] of options)if(!(z&mask)){
       if(mode===1&&k===0&&h>=11)continue;
       d[r]=h;if(rec(k+1,mask|z))return true;
     }d[r]=-1;return false;}
   rec(0,0);return found;
 }
 function search(ids,dec=null){
   const [a,b,c]=ord,first=c22CanonicalA(M.map(r=>r[a]),base,P[a]);
   let ab=0,ac=0,tried=0,bc=0,cycles=0,fit=null,anchors=0;const rows=[];
   for(const ii of ids){const I=first[ii],B=[],C=[];
     for(let J=0;J<P[b].length;J++)if(getPair(a,b,I,J))B.push(J);
     for(let K=0;K<P[c].length;K++)if(getPair(a,c,I,K))C.push(K);
     ab+=B.length;ac+=C.length;anchors++;let cut=false;
     for(const J of B){for(const K of C){tried++;let key=J*P[c].length+K,res=pairFilters.get(key);
       if(res===undefined){res=getPair(b,c,J,K);pairFilters.set(key,res);}
       if(!res)continue;bc++;
       getPair(a,b,I,J,1,d=>{
         let stop=false;getPair(a,c,I,K,1,e=>{
           const forced=d.map((x,r)=>x>=0&&e[r]>=0?(e[r]-x+22)%22:-1);cycles++;
           getPair(b,c,J,K,2,f=>{fit={a,b,c,I,J,K,d,e,f};stop=!dec||dec(fit);return stop;},forced);
           return stop;});return stop;});
       if(fit){cut=true;break;}
     }if(cut)break;}
     rows.push([ii,I,B.length,C.length]);if(cut)break;
   }
   return{anchors,ab,ac,tried,bc,cycles,fit,rows,total:first.length};
 }
 return{getPair,search};
}

function c22Run(j,lo=0,hi=Infinity){
 const M=c22Matrices().matrices[j],base=layer22Cells(),make=c22Shapes,run=c22Executor,P=[0,1,2].map(c=>make(M.map(r=>r[c]),base)),o=[0,1,2].sort((a,b)=>P[a].length-P[b].length),N=c22CanonicalA(M.map(r=>r[o[0]]),base,P[o[0]]).length,ids=Array.from({length:Math.max(0,Math.min(hi,N)-lo)},(_,i)=>lo+i),q=run(M,base,P,o).search(ids);
 if(q.fit){
 const {a,b,c,I,J,K,d,e,f}=q.fit,ind=[];ind[a]=I;ind[b]=J;ind[c]=K;const X=Array.from({length:6},()=>[0,0,0]);
 for(let r=0;r<6;r++){if(M[r][a]){X[r][a]=0;if(M[r][b])X[r][b]=d[r];if(M[r][c])X[r][c]=e[r];}else if(M[r][b]&&M[r][c])X[r][c]=f[r];}
 const block=M.map((row,r)=>row.flatMap((n,c)=>base[n][P[c][ind[c]][r]][0].map(v=>22*c+(v+X[r][c])%22)));
 block.push([0,11,22,33,44,55]);const D=new Map;for(const r of block)for(let i=0;i<22;i++){let v=r.map(x=>x-(x%22)+(x+i)%22).sort((a,b)=>a-b);D.set(v.join(','),v);}
 const all=[...D.values()],pairs=new Set;for(let r of all){if(new Set(r).size!==6)throw Error('repeat');for(let i=0;i<6;i++)for(let k=0;k<i;k++){let p=r[k]*66+r[i];if(pairs.has(p))throw Error('bad physical');pairs.add(p);}}
 if(all.length!==143||pairs.size!==2145)throw Error('wrong counts');q.blocks=block;q.full=all;}
 return{j,lo,hi:Math.min(hi,N),...q};
}
export {c22Matrices,layer22Cells,c22Shapes,c22CanonicalA};
if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
const j=Number(process.argv[2]??0), lo=Number(process.argv[3]??0), hi=Number(process.argv[4]??999);
assert(Number.isInteger(j)&&j>=0&&j<5&&Number.isInteger(lo)&&lo>=0&&Number.isInteger(hi)&&lo<hi);
console.log(JSON.stringify(c22Run(j,lo,hi)));
}

import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {fileURLToPath} from 'node:url';
const local=path.dirname(fileURLToPath(import.meta.url));
const root=path.dirname(local);
function archive(stem){
 const meta=JSON.parse(fs.readFileSync(path.join(root,stem+'.json'),'utf8'));
 const payload=execFileSync('xz',['-dc'],{input:Buffer.from(fs.readFileSync(path.join(root,stem+'.xz.b64'),'utf8'),'base64'),maxBuffer:16*1024*1024});
 let i=0,bag={};for(const row of meta){const b=payload.subarray(i,i+row.bytes);i+=b.length;
  if(b.length!==row.bytes||crypto.createHash('sha256').update(b).digest('hex')!==row.sha256)throw Error('corrupt input '+row.path);
  bag[row.path]=b.toString('utf8');}
 if(i!==payload.length)throw Error('archive suffix');return bag;
}
const seven=archive('seven-results'),initial=archive('heavy-results');
const parse=x=>x.trim().split('\n').map(s=>s.split(' ').map(Number));

function geometry(d) {
 const N=3**d, sums=new Uint8Array(81*81), opposite=new Uint16Array(N), norm=new Uint16Array(N);
 for(let x=0;x<81;x++)for(let y=0;y<81;y++)sums[x*81+y]=(x%3+y%3)%3+3*sums[(x/3|0)*81+(y/3|0)];
 const add=(x,y)=>sums[(x%81)*81+y%81]+81*sums[(x/81|0)*81+(y/81|0)];
 for(let k=0;k<N;k++){opposite[k]=add(k,k);norm[k]=Math.min(k,opposite[k]);}
 function sec(a,b){return [norm[add(a,b)],norm[add(a,opposite[b])]];}
 function plane(q){let S=new Set(q);for(let i=0;i<4;i++)for(let j=0;j<i;j++)for(const v of sec(q[i],q[j]))S.add(v);if(S.size!==13)throw Error('nonquadrangle');return {q,ord:[...S].filter(p=>!q.includes(p))};}
 function fourth(a,b,c){let q=[];for(let bb of [b,opposite[b]])for(let cc of [c,opposite[c]])q.push(norm[add(add(a,bb),cc)]);return q;}
 return {N,norm,opposite,add,sec,plane,fourth};
}

function allPairLayouts(SM,layout,geo,capWindows=0) {
 const X=SM.slice(3),H=X.slice(0,5),signed=new Set(X),Q=layout.blocks.map(inds=>geo.plane(inds.map(i=>X[i]))),base=[];
 const signedSec=new Set(X);for(let i=0;i<X.length;i++)for(let j=0;j<i;j++)for(let o of geo.sec(X[i],X[j]))signedSec.add(o);
 for(let h=0;h<5;h++)for(let g=h+1;g<5;g++)if(!Q.some(q=>q.q.includes(H[h])&&q.q.includes(H[g])))base.push([h,g]);
 if(base.length!==4)throw Error('wrong host count');
 function agree(a,b){return !a.ord.some(v=>b.q.includes(v)||b.ord.includes(v))&&!b.ord.some(v=>a.q.includes(v))&&a.q.filter(v=>b.q.includes(v)).length<=1;}
 const A=base.map(([h,g])=>{let arr=[];for(let i=5;i<18;i++){let a=H[h],b=H[g],c=X[i];for(let y of geo.fourth(a,b,c)){if(signedSec.has(y))continue;let P=geo.plane([a,b,c,y]);if(P.ord.some(x=>signed.has(x))||Q.some(q=>!agree(P,q)))continue;
 if(H.some((h,i)=>H.some((g,j)=>i<j&&H.some((l,k)=>j<k&&geo.fourth(h,g,l).includes(y)))))continue;
 let good=true;for(let h0 of H){for(let o of geo.sec(h0,y)){if(Q.some(q=>q.ord.includes(o))||(P.ord.includes(o)&&!P.q.includes(h0)))good=false;}}if(!good)continue;
 arr.push({...P,y,light:c});}}return arr;});
 const ar=A.map((x,j)=>j).sort((a,b)=>A[a].length-A[b].length),out=[],chosen=[],counts={singles:A.map(x=>x.length),nodes:0,ten:0,withPool:0,bestPool:0};let limit=false;
 function consistent(c){for(const b of chosen){if(!agree(c,b))return false;if(c.y!==b.y){if(geo.sec(c.y,b.y).some(z=>signed.has(z)))return false;
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){if(geo.fourth(H[i],H[j],c.y).includes(b.y))return false;}
 }for(let h of H)for(const [u,P]of [[c.y,b],[b.y,c]]){if(P.q.includes(h)&&P.q.includes(u))continue;if(geo.sec(h,u).some(z=>P.ord.includes(z)))return false;}
 }return true;}
 function dfs(i){counts.nodes++;if(i===4){let vs=[...new Set(chosen.map(c=>c.y))];for(let n=0;n<vs.length;n++)for(let m=0;m<n;m++)if(geo.sec(vs[n],vs[m]).some(o=>vs.includes(o)))return;counts.ten++;let known=vs,hosts=[...Q,...chosen];let pool=[];
 if(capWindows>0&&counts.withPool<capWindows){for(let y=1;y<geo.N;y++){if(geo.norm[y]!==y||signedSec.has(y)||known.includes(y))continue;
  if(hosts.some(q=>q.ord.includes(y))||known.some(v=>geo.sec(y,v).some(t=>signed.has(t)||known.includes(t)))||known.some(v=>X.some(x=>geo.sec(v,x).includes(y))))continue;
  let good=true;for(let h of H)for(let o of geo.sec(h,y))if(hosts.some(q=>q.ord.includes(o)))good=false;if(!good)continue;
  if(H.some((h,i)=>H.some((g,j)=>i<j&&(H.some((l,k)=>j<k&&geo.fourth(h,g,l).includes(y))||known.some(v=>geo.fourth(h,g,v).includes(y))))))continue;pool.push(y);
  }counts.bestPool=Math.max(counts.bestPool,pool.length);counts.withPool++;
 }if(out.length<Math.max(1,capWindows)){out.push({planes:chosen.map(c=>c.q),heavy:known,pool});}return;}
 for(const c of A[ar[i]]){if(!consistent(c))continue;chosen.push(c);dfs(i+1);chosen.pop();}}
 dfs(0);return {counts,examples:out};
}
const layouts=JSON.parse(initial['signed-subsystems.json']),samples=parse(seven['rank-seven-six-witnesses.tsv']),G=geometry(7);
const ledger=JSON.parse(fs.readFileSync(path.join(local,'first-six-signed-boards.json'),'utf8'));
const lo=Number(process.argv[2]||0),hi=Number(process.argv[3]||samples.length);
if(!Number.isInteger(lo)||!Number.isInteger(hi)||lo<0||lo>=hi||hi>samples.length)throw Error('range');
let n=0;
for(let i=lo;i<hi;i++){let a=samples[i],result=allPairLayouts(a,layouts[a[0]],G);
 let actual={j:i,model:a[0],sign:a[1],mixedPlaneOptions:result.counts.singles,nodes:result.counts.nodes,completed:result.counts.ten,first:result.examples[0]?.planes};
 if(JSON.stringify(actual)!==JSON.stringify(ledger[i]))throw Error('census mismatch '+i);
 n+=actual.completed;console.log(i,actual.completed);}
console.log('PASS',hi-lo,'signed examples,',n,'ten-plane candidates');

'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),mod=(a,b)=>(a%b+b)%b,egcd=(a,b)=>{if(!b)return [Math.sign(a),0];const [x,y]=egcd(b,a%b);return [y,x-Math.trunc(a/b)*y];},dot=(a,b)=>a.reduce((s,q,i)=>s+q*b[i],0),eye=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j))),comb=(a,b,x,y)=>a.map((q,i)=>x*q+y*b[i]);
function isolate(a){const n=a.length,M=eye(n),k=a.findIndex(x=>x!==0);if(k<0)throw Error('zero character');[M[0],M[k]]=[M[k],M[0]];
 for(let j=1;j<n;j++){const s=dot(M[0],a),t=dot(M[j],a);if(!t)continue;const g=gcd(s,t),[p,q]=egcd(s,t),u=M[0],v=M[j];M[0]=comb(u,v,p,q);M[j]=comb(u,v,-t/g,s/g);}if(dot(M[0],a)<0)M[0]=M[0].map(v=>-v);
 if(M.slice(1).some(q=>dot(q,a)))throw Error('invalid integral kernel');return M;}
function rowHNF(A){A=A.map(q=>q.slice());if(!A.length)return A;let i=0;for(let j=0;j<A[0].length&&i<A.length;j++){const k=A.findIndex((q,n)=>n>=i&&q[j]);if(k<0)continue;[A[i],A[k]]=[A[k],A[i]];
 for(let n=i+1;n<A.length;n++)if(A[n][j]){const a=A[i],b=A[n],x=a[j],y=b[j],g=gcd(x,y),[p,q]=egcd(x,y);A[i]=comb(a,b,p,q);A[n]=comb(a,b,-y/g,x/g);}if(A[i][j]<0)A[i]=A[i].map(x=>-x);for(let n=0;n<i;n++)A[n]=comb(A[n],A[i],1,-Math.floor(A[n][j]/A[i][j]));i++;}return A.slice(0,i);}
function kernel(rows,n){let K=eye(n);for(const a of rows){const b=K.map(q=>dot(q,a));if(!b.some(Boolean))continue;const M=isolate(b).slice(1);K=M.map(v=>Array.from({length:n},(_,i)=>v.reduce((s,t,j)=>s+t*K[j][i],0)));}return rowHNF(K);}
function permutations(a){if(!a.length)return [[]];return a.flatMap((v,i)=>permutations(a.filter((_,j)=>i!==j)).map(q=>[v,...q]));}
const perm=permutations([0,1,2,3,4]);function canonical(z){let best=null,frame=null;for(const w of perm){const P=w.slice(1).map(i=>z.P[i].map((x,k)=>x-z.P[w[0]][k])),K=kernel(Array.from({length:z.d},(_,j)=>P.map(p=>p[j])),4),p=P.map(q=>q[z.d]);
 for(const sign of [1,-1]){const key=JSON.stringify(K.map(q=>{const x=mod(sign*dot(q,p),z.h),g=gcd(x,z.h);return [...q,x/g,z.h/g];}));if(best===null||key<best){best=key;frame={permutation:w,phaseSign:sign};}}}return {key:best,frame};}
function chords(z){const H=new Map(),key=p=>[...p.slice(0,z.d),mod(p[z.d],z.h)].join();for(let i=0;i<5;i++)for(let j=0;j<i;j++){const a=z.P[i].map((x,k)=>x-z.P[j][k]),b=a.map(x=>-x);a[z.d]=mod(a[z.d],z.h);b[z.d]=mod(b[z.d],z.h);if(a.every(q=>q===0))return null;const name=[key(a),key(b)].sort()[0];H.set(name,name.split(',').map(Number));}return [...H.values()];}
function section(z,a){const A=a.slice(0,z.d),j=a[z.d];if(!A.some(Boolean))return [];const M=isolate(A),g=dot(M[0],A),h=z.h*g,out=[];for(let k=0;k<g;k++){const p=z.P.map(q=>[...M.slice(1).map(r=>dot(r,q)),mod(q[z.d]*g+dot(M[0],q)*(-j+z.h*k),h)]),s=p.map(q=>q.at(-1)).reduce(gcd,h);out.push({d:z.d-1,h:h/s,P:p.map(q=>[...q.slice(0,-1),q.at(-1)/s])});}return out;}
function directFive(k){const seed={d:4,h:1,P:[[0,0,0,0,0],...eye(4).map(v=>[...v,0])]},queue=[seed],seen=new Set(),states=[],terminal=[];
 for(let n=0;n<queue.length;n++){const z=queue[n],H=chords(z);if(!H)continue;const {key,frame}=canonical(z);if(seen.has(key))continue;seen.add(key);const record={...z,H,canonicalRelations:JSON.parse(key),frame};states.push(record);if(H.length<=k){terminal.push(record);continue;}
 // A subset of k+1 distinct generic square values must contain a colliding pair at every specialization with at most k values.
 const pick=H.slice(0,k+1);for(let i=0;i<pick.length;i++)for(let j=0;j<i;j++)for(const sign of [-1,1])queue.push(...section(z,pick[i].map((x,l)=>x+sign*pick[j][l])));}
 return {cutoff:k,canonicalStates:states.length,terminal};}
module.exports={directFive,canonical,chords,section};
function cli(){const fs=require('fs'),k=Number(process.argv[2]);if(k!==7&&k!==8)throw Error('use cutoff 7 or 8');console.log(JSON.stringify(directFive(k)));}if(require.main===module)cli();

'use strict';
const Z=100000000n, Q=1000000000000n;
function floor(a,b){return a/b-(a%b<0n?1n:0n);}function ceil(a,b){return -floor(-a,b);}
function factorial(k){let v=1n;for(let i=2;i<=k;i++)v*=BigInt(i);return v;}
function weights(f){const n=f.length;let w=Array(n).fill(1);for(let k=0;k<85;k++)w=f.map((_,i)=>Math.sqrt(w[i]/f.reduce((s,__,j)=>s+f[Math.abs(i-j)]*w[j],0)));return w.map(x=>Math.max(1,Math.round(x*n*10000)));}
function logLow(a,b){if(a<=0n||b<=0n)throw Error('positive ratio');const w=a-b,v=a+b,tail=w<0n?ceil(2n*Q*(-w)**5n,5n*v**3n*(v*v-w*w)):0n;return floor(2n*Q*w,v)+floor(2n*Q*w**3n,3n*v**3n)-tail;}
function frozen(f,k,natural,c=weights(f)){const n=f.length,G=k.length,group=k.flatMap((v,g)=>Array(v).fill(g)),indices=k.map((_,i)=>i).sort((a,b)=>k[a]-k[b]),last=indices.pop();
 if(group.length!==n||c.some(v=>!Number.isSafeInteger(v)||v<=0)||k.some(x=>!Number.isInteger(x)||x<1))throw Error('partition');
 const stride=[];let size=1;for(const g of indices){stride.push(size);size*=k[g]+1;}
 const used=new Int16Array(size),add=indices.map(()=>new Uint8Array(size));for(let s=0;s<size;s++)for(let l=0;l<indices.length;l++){const g=indices[l],u=Math.floor(s/stride[l])%(k[g]+1);used[s]+=u;add[l][s]=Number(u<k[g]);}
 function groups(v){return v.map((_,i)=>{const a=Array(G).fill(0);for(let j=0;j<n;j++)a[group[j]]+=v[Math.abs(i-j)]*c[j];if(!a.every(x=>Number.isSafeInteger(x)&&x>0))throw Error('positive cell');return a;});}
 const b=groups(f),fw=[],mass=Array(n);let d=Array(size).fill(0n);d[0]=1n;for(let i=0;i<n;i++){fw.push(d);let next=Array(size).fill(0n);const w=b[i].map(BigInt);for(let s=0;s<size;s++)if(d[s]){if(i-used[s]<k[last])next[s]+=d[s]*w[last];for(let l=0;l<indices.length;l++)if(add[l][s])next[s+stride[l]]+=d[s]*w[indices[l]];}d=next;}const coeff=d[size-1];let adj=Array(size).fill(0n);adj[size-1]=1n;
 for(let i=n-1;i>=0;i--){const t=Array(G).fill(0n),prev=Array(size).fill(0n),w=b[i].map(BigInt);for(let s=0;s<size;s++){const x=i-used[s];if(x<0||x>k[last])continue;
 if(x<k[last]){t[last]+=fw[i][s]*adj[s];prev[s]+=w[last]*adj[s];}
 for(let l=0;l<indices.length;l++)if(add[l][s]){const g=indices[l],v=adj[s+stride[l]];t[g]+=fw[i][s]*v;prev[s]+=w[g]*v;}}
 mass[i]=t.map((v,g)=>v*w[g]);if(mass[i].reduce((a,b)=>a+b,0n)!==coeff)throw Error('row occupancy');adj=prev;}
 for(let g=0;g<G;g++)if(mass.reduce((s,r)=>s+r[g],0n)!==BigInt(k[g])*coeff)throw Error('group occupancy');
 const ml=mass.map(r=>r.map(x=>Number(Z*x/coeff))),mh=mass.map(r=>r.map(x=>Number(ceil(Z*x,coeff))));
 const C=coeff*k.reduce((p,v)=>p*factorial(v),1n),D=BigInt(natural)*c.reduce((p,v)=>p*BigInt(v),1n)*k.reduce((p,v)=>p*BigInt(v)**BigInt(v),1n),base=logLow(C,D);
 function price(v){if(v.length!==n||v[0]!==0||!v.every(x=>Number.isInteger(x)&&x>=0&&x<n)||new Set(v).size!==n)throw Error('permutation');const S=groups(v),low=Array(n).fill(0),high=Array(n).fill(0),floorRow=Array(G).fill(0);let sum=0n;for(let i=0;i<n;i++){const row=Array(G).fill(Infinity);for(let g=0;g<G;g++)sum+=mass[i][g]*logLow(BigInt(S[i][g]),BigInt(b[i][g]));for(let j=0;j<n;j++){const g=group[j],a=c[j]*v[Math.abs(i-j)],den=S[i][g],num0=ml[i][g]*a,num1=mh[i][g]*a;if(!Number.isSafeInteger(num1+den))throw Error('integer envelope');const lo=Math.floor(num0/den),hi=Math.ceil(num1/den);if(lo*den>num0||(lo+1)*den<=num0||hi*den<num1||(hi-1)*den>=num1)throw Error('integer quotients');low[j]+=lo;high[j]+=hi;row[g]=Math.min(row[g],lo);}for(let g=0;g<G;g++)floorRow[g]+=row[g];}
 let penalty=0n;const a=Number(Z);for(let g=0;g<G;g++){let ss=0n;for(let j=0;j<n;j++)if(group[j]===g){const e0=a-high[j],e1=a-low[j];if(e0< -floorRow[g])return {strict:false,reason:'margin'};ss+=BigInt(Math.max(Math.abs(e0),Math.abs(e1)))**2n;}if(ss){if(!floorRow[g])return {strict:false,reason:'zero repair'};penalty+=ceil(Q*ss,Z*BigInt(floorRow[g]));}}
 const lower=base+floor(sum,coeff)-penalty;return{strict:lower>0n,logTrillionths:String(lower)};}
 return{price,baseLog:String(base),column:c,groups:k};}
module.exports={frozen,weights,logLow};
'use strict';
function directCheck(targets){
 const N=Math.max(...targets),deps=new Set([2]),factor=n=>{let fs=[];for(let i=2;i*i<=n;i++)if(n%i===0){let e=0;while(n%i===0){n/=i;e++;}fs.push([i,e]);}if(n>1)fs.push([n,1]);return fs;};
 let meta={};function visit(l){if(meta[l])return;if(l===2){meta[l]={d:1,fac:[],b:0};return;}let z=1,d=0;do{z=2*z%l;d++;}while(z!==1);let fs=factor(d),x=(1n<<BigInt(d))-1n,b=0;while(x%BigInt(l)===0n){x/=BigInt(l);b++;}meta[l]={d,fac:fs,b};for(let [q]of fs){deps.add(q);visit(q);}}
 visit(2);for(let l of targets){deps.add(l);visit(l);}const pd=[...deps].sort((a,b)=>a-b),V={},D={},G={},U={};
 for(let l of pd){V[l]=new Uint16Array(N+1);D[l]=new Uint32Array(N+1);G[l]=new Uint32Array(N+1);U[l]=new Uint32Array(N+1);for(let k=l;k<=N;k+=l)V[l][k]=1+V[l][k/l];}
 for(let w=2;w<=N;w++){let div=[];for(let j=2;j<=w;j++)if(w%j===0)div.push([j,w/j]);
 for(let l of pd){let e=0,u=U[l][w-1],z=meta[l];for(let [j,h]of div){let m=V[l][j]+U[l][h];if(m>u)u=m;
 if(l>2&&z.fac.every(([q,a])=>V[q][j]+U[q][h]>=a))e=Math.max(e,z.b+m);}
 G[l][w]=e;let den=D[l][w-1];if(l>2){for(let k=2;k<=w;k++)if(G[l][k])den=Math.max(den,D[l][w-k]+G[l][k]);}
 D[l][w]=den;U[l][w]=Math.max(u,den-z.b);if(Math.max(u,den)>1000000)throw Error('direct range');}}
 return targets.map(p=>[p,U[p][Math.floor(p/2)],D[p][p],meta[p].b]);}
function run(){const primes=[7,11,13,17,19,23,29,37,43,47,53,59,67,79,83,103,107,139,149,167,173,263,269,283,317,347,359,383,479,499,557,643,719,1319,1439,1487,1997,2083],expected=[1,0,1,1,1,1,1,2,2,1,1,0,2,2,1,2,0,2,2,1,2,1,2,2,2,0,1,1,2,2,2,2,1,2,1,2,2,2],rows=directCheck(primes);for(let i=0;i<rows.length;i++){let[p,U,E,b]=rows[i];if(p!==primes[i]||U||Math.max(0,E-b)!==expected[i])throw Error('incorrect ordinal '+p);}return {eligible:rows.length,maximumOrder:Math.max(...primes),rows};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));

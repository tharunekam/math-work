#!/usr/bin/env node
'use strict';
function signedMaskTable(limit){
 const N=256,INF=10000,enc=(a,b,u,v)=>((a*4+b)*4+u)*4+v,pop=[0,1,1,2];
 function charge(a,b,u,v){let q=0;for(const bit of [1,2]){if(a&bit)q-=+(b!==3||!(u&bit)||!(v&bit));else q+=+(b!==0||!!(u&bit)||!!(v&bit));}return q;}
 const R=Array.from({length:N},()=>[]);for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let u=0;u<4;u++)for(let v=0;v<4;v++){
 const z=enc(a,b,u,v);for(let c=0;c<4;c++)for(let d=0;d<4;d++)for(let e=0;e<4;e++)for(let f=0;f<4;f++){
 const lo=charge(a,b,u,f)+charge(b,a,v,c);R[z].push([enc(c,d,b,e),enc(e,f,d,a),lo]);}}
 const alloc=()=>Array.from({length:N},()=>new Int16Array(limit+1).fill(INF));let tab=alloc();
 // Zero high support on base half-tree: outside translation inputs may create exterior vertices on its root edge.
 for(let u=0;u<4;u++)for(let v=0;v<4;v++)tab[enc(0,0,u,v)][0]=pop[u]+pop[v];
 let it=0;for(;it<limit+10;it++){const E=alloc();let ch=0;
 for(let z=0;z<N;z++){const p=z>>4,h=pop[p>>2]+pop[p%4],row=E[z];for(const [i,j,c]of R[z]){
 for(let x=0;x+h<=limit;x++){const l=tab[i][x];if(l===INF)continue;for(let y=0;y+x+h<=limit;y++){const r=tab[j][y];if(r===INF)continue;const s=l+r+c;if(s<row[h+x+y])row[h+x+y]=s;}}}
 for(let i=0;i<=limit;i++)if(row[i]!==tab[z][i])ch++;}
 tab=E;if(!ch)break;}if(it===limit+10)throw Error('mask closure');
 return {min:[...tab[0]],it};
}
function fullProfile(n,projective){
 const mod=x=>(x%n+n)%n,eg=(a,b)=>{if(!b)return[a,1,0];const [d,u,v]=eg(b,a%b);return[d,v,u-Math.floor(a/b)*v];};
 const d0=new Int16Array(n*n),b0=new Int16Array(n*n),valid=new Uint8Array(n*n);
 for(let a=0;a<n;a++)for(let c=0;c<n;c++){const [f,p,q]=eg(a,c),[d,v]=eg(f,n);if(d!==1)continue;const i=a*n+c;valid[i]=1;d0[i]=mod(p*v);b0[i]=mod(-q*v);}
 const sz=n**3,seen=new Uint8Array(sz),list=new Uint32Array(sz);let total=0;
 function put(a,c,b,d,h){const p=a*n+c;if(!valid[p])throw Error('det');const k=mod(d0[p]*(b-b0[p])-b0[p]*(d-d0[p])),i=p*n+k;if(!seen[i]){seen[i]=h+1;list[total++]=i;}}
 put(1,0,0,1,0);if(projective)put(n-1,0,0,n-1,0);
 let counts=[];for(let j=0;j<total;j++){const i=list[j],p=Math.floor(i/n),k=i%n,a=Math.floor(p/n),c=p%n,b=mod(b0[p]+k*a),d=mod(d0[p]+k*c),h=seen[i]-1;counts[h]=(counts[h]||0)+1;
 put(b,d,mod(-a),mod(-c),h+1);if(!projective)put(mod(-b),mod(-d),a,c,h+1);
 put(a,c,mod(b+a),mod(d+c),h+1);put(a,c,mod(b-a),mod(d-c),h+1);}
 if(projective&&n>2)counts=counts.map(x=>x/2);return counts;
}
module.exports={signedMaskTable,fullProfile};
if(require.main===module){
const expected=[0,3,4,4,4,4,4,4,3,3,2,1,0,1,0,1,0,0,-1];
const got=signedMaskTable(18).min;
if(String(got)!==String(expected))throw Error('signed Bellman bound');
console.log(JSON.stringify({signed:got}));
const alpha=((11+Math.sqrt(117))/2)**(1/8);
const cutoff=L=>Math.floor(Math.max(L,Math.sqrt(2+alpha**L+alpha**(-L))));
const projectiveCut=cutoff(29),signedCut=cutoff(33);
const qEx=[],gEx=[];
for(let n=2;n<=signedCut;n++){const G=fullProfile(n,false),Q=n<=projectiveCut?fullProfile(n,true):[];
for(const [sizes,k,out]of [[G,17,gEx],[Q,15,qEx]]){let tail=0;for(let d=sizes.length-1;d>0;d--){tail+=sizes[d];if(tail<=k&&sizes[d]>sizes[d-1])out.push([n,d,tail,sizes[d-1],sizes[d]]);}}}
const expQ=[[2,1,5,1,2],[3,2,8,3,4],[3,1,11,1,3],[4,3,15,5,6]],expG=[[2,1,5,1,2],[3,3,10,9,10]];
if(JSON.stringify(qEx)!==JSON.stringify(expQ)||JSON.stringify(gEx)!==JSON.stringify(expG))throw Error('true principal-level cases');
console.log(JSON.stringify({projectiveCut,signedCut,projectiveExceptions:qEx,signedExceptions:gEx}));
}

'use strict';

function arithmeticRows(window) {
 const vertices=Array.from({length:17},(_,i)=>i), rest=vertices.filter(i=>!window.includes(i)), residues=new Set([1,2,4,8,9,13,15,16]),power=[1,3,9,27,54,108,216], sz=m=>m.toString(2).replaceAll('0','').length;
 function determinant(a){let previous=1,sign=1;for(let k=0;k<a.length-1;k++){let j=k;while(j<a.length&&!a[j][k])j++;if(j===a.length)return 0;if(j!==k){[a[k],a[j]]=[a[j],a[k]];sign=-sign;}const pivot=a[k][k];for(let i=k+1;i<a.length;i++)for(let l=k+1;l<a.length;l++){let z=pivot*a[i][l],w=a[i][k]*a[k][l];if(!Number.isSafeInteger(z)||!Number.isSafeInteger(w)||!Number.isSafeInteger(z-w))throw Error('unsafe integer product');let v=(z-w)/previous;if(!Number.isSafeInteger(v))throw Error('inexact small Bareiss quotient');a[i][l]=v;}previous=pivot;}return sign*a.at(-1).at(-1);}
 const shifts=Array.from({length:128},(_,m)=>power.reduce((a,x,i)=>a+x*((m>>i)&1),0)),raw=[];
 for(let mask=0;mask<512;mask++)if(sz(mask)===5){const I=rest.filter((_,i)=>(mask>>i)&1),J=rest.filter((_,i)=>!((mask>>i)&1));
    raw.push(shifts.map((_,m)=>{let W=window.filter((_,i)=>!((m>>i)&1)),r=W.concat(I),c=W.concat(J);return determinant(r.map(i=>c.map(j=>Number(residues.has((j-i+17)%17)))));}));}
 return shifts.slice(0,8).flatMap(shift=>raw.map(r=>{let a=new Int16Array(432);r.forEach((v,i)=>a[shift+shifts[i]]=v);return a;}));
}
function modularMinor(rows,p,seed){
 const n=rows.length,m=rows[0].length,mod=x=>(x%p+p)%p;let z=seed>>>0;function next(){return z=(Math.imul(1664525,z)+1013904223)>>>0;}
 function perm(k){let a=Array.from({length:k},(_,i)=>i);if(seed)for(let i=k-1;i>0;i--){let j=next()%(i+1);[a[i],a[j]]=[a[j],a[i]];}return a;}
 let R=perm(n),C=perm(m),base=[],ri=[],ci=[];const inv=Array.from({length:p},(_,i)=>i?Array.from({length:p},(_,k)=>k).find(k=>i*k%p===1):0);for(const i of R){let a=Int16Array.from(C,j=>mod(rows[i][j]));for(let k=0;k<m;k++){let v=a[k];if(!v)continue;if(base[k]){let old=base[k];for(let j=k;j<m;j++)a[j]=mod(a[j]-v*old[j]);}else{let u=inv[v];for(let j=k;j<m;j++)a[j]=a[j]*u%p;base[k]=a;ci.push(C[k]);ri.push(i);break;}}if(ri.length===326)break;}return {prime:p,seed,ri,ci};}
function integralMinor(rows,m){const n=m.ri.length,a=m.ri.map(i=>m.ci.map(j=>BigInt(rows[i][j])));let previous=1n,sign=1n;
 for(let k=0;k<n-1;k++){let j=k;while(j<n&&a[j][k]===0n)j++;if(j===n)return 0n;if(j!==k){[a[j],a[k]]=[a[k],a[j]];sign=-sign;}const r=a[k],pivot=r[k];for(let i=k+1;i<n;i++){let u=a[i],v=u[k];for(let j=k+1;j<n;j++)u[j]=(pivot*u[j]-v*r[j])/previous;}previous=pivot;}return sign*a[n-1][n-1];}
function integralRank(){let gcd=(a,b)=>b?gcd(b,a%b):a, all=[];let rows=arithmeticRows([0,1,2,3,4,5,6]);let g=0n;for(const [p,seed]of [[101,0],[103,135791]]){let m=modularMinor(rows,p,seed);if(m.ri.length!==326)throw Error('minor dimension');let d=integralMinor(rows,m);if(d%BigInt(p)===0n)throw Error('zero pivot determinant');g=gcd(g,d<0n?-d:d);all.push({...m,determinant:String(d)});}if(g!==2n**466n*17n**129n*53n)throw Error('gcd');
 const special=[0,1,2,3,4,5,7],alt=arithmeticRows(special),m=modularMinor(alt,53,42);if(m.ri.length!==326)throw Error('alternate prime');
 return {fieldExceptions:[2,17],window:[0,1,2,3,4,5,6],windowOverlap:6,partialProductRank:326,integerMinors:all,gcd:String(g),gcdFactorization:{2:466,17:129,53:1},alternativeWindow:special,alternativeOverlap:5,prime53:m};}

function projectionGcd(){const V=Array.from({length:17},(_,i)=>i),Q=[1,2,4,8,9,13,15,16],S=new Set(Q),F=[];for(let i=0;i<17;i++)for(let j=i+1;j<17;j++)for(let k=j+1;k<17;k++)for(let l=k+1;l<17;l++)F.push([i,j,k,l]);const enc=a=>a.reduce((s,i)=>s+(1<<i),0),seen=new Set(),orbits=[];
 const perm=[];function permutations(xs,rest,sg){if(!rest.length){perm.push([xs,sg]);return;}rest.forEach((v,i)=>permutations(xs.concat(v),rest.filter(x=>x!==v),i%2?-sg:sg));}permutations([],[0,1,2,3],1);
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(const I of F){if(seen.has(enc(I)))continue;let orbit=new Set();for(const a of Q)for(const b of V)orbit.add(enc(I.map(i=>(a*i+b)%17)));for(const w of orbit)seen.add(w);let g=0n,saved=[];
 for(const K of F){let u=0,v=0;for(const [per,sg]of perm){let a=sg,b=0;for(let k=0;k<4;k++){const i=I[k],j=K[per[k]],c=17*Number(S.has((i-j+17)%17))-8,d=17*Number(i===j)-1;[a,b]=[a*c+4*b*d,a*d+b*c+b*d];}u+=a;v+=b;}let n=BigInt(u)**2n+BigInt(u)*BigInt(v)-4n*BigInt(v)**2n;if(n<0n)n=-n;let z=gcd(g,n);if(z!==g){g=z;saved.push({columns:K,constant:u,linear:v,norm:String(n)});}if(g){let t=g;while(t%2n===0n)t/=2n;while(t%17n===0n)t/=17n;if(t===1n)break;}}
 let t=g,a=0,b=0;while(t&&t%2n===0n){a++;t/=2n;}while(t&&t%17n===0n){b++;t/=17n;}if(t!==1n)throw Error('extra spectral prime');orbits.push({rows:I,orbitSize:orbit.size,witnesses:saved,gcd:String(g),two:a,seventeen:b});}
 if(seen.size!==2380||orbits.length!==22)throw Error('orbit census');return {fourSets:seen.size,orbits};}

console.log(JSON.stringify({integral:integralRank(),projection:projectionGcd()},null,2));

"use strict";
function check(){
 const counts={moduliExhaustiveCosets:0,cosetFamilies:0,alignedEqualityChecks:0,moduliExhaustiveSupports:0,supports:0,compressionSteps:0,boxOccupancyChecks:0,orderLengthChecks:0,actualAPFamilies:0,actualAPRows:0,nearFullChecks:0,negativeControls:0,failures:0};
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const divs=m=>Array.from({length:m},(_,i)=>i+1).filter(t=>m%t===0);
 const phi=t=>Array.from({length:t},(_,i)=>i).filter(i=>gcd(i,t)===1).length;
 const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n};
 const mask=(xs)=>xs.reduce((z,x)=>z|(1n<<BigInt(x)),0n);
 const checkThat=(x,msg)=>{if(!x){counts.failures++;throw Error(msg)}};
 const cosets=(m,t)=>Array.from({length:m/t},(_,a)=>mask(Array.from({length:t},(_,j)=>a+j*(m/t))));
 const powers=m=>{let out=[];for(let p=2;p<=m;p++){if(m%p)continue;let q=1;while(m%p===0){m/=p;q*=p}out.push(q)}return out};
 const compile=m=>{let ps=powers(m),rank=ps.map(q=>{let v=Array.from({length:q},(_,i)=>i).sort((a,b)=>gcd(b,q)-gcd(a,q)||a-b);let r=[];v.forEach((x,i)=>r[x]=i);return r});let coords=Array.from({length:m},(_,x)=>ps.map((q,i)=>rank[i][x%q]));let fibres=ps.map((q,i)=>{let mp=new Map();for(let x=0;x<m;x++){let key=coords[x].filter((_,j)=>i!==j).join(",");if(!mp.has(key))mp.set(key,[]);mp.get(key).push(x)}return [...mp.values()].map(f=>f.sort((a,b)=>coords[a][i]-coords[b][i]))});return fibres};
 const compress=(m,A,fibres)=>{for(const fs of fibres){let B=0n;for(const f of fs){let count=0;for(const x of f)if(A&(1n<<BigInt(x)))count++;for(let j=0;j<count;j++)B|=1n<<BigInt(f[j])}checkThat(pop(A)===pop(B),"compression cardinality");counts.compressionSteps++;A=B}return A};
 for(let m=1;m<=20;m++){const ts=divs(m),cs=ts.map(t=>cosets(m,t)); counts.moduliExhaustiveCosets++;function rec(i,U,V){if(i===ts.length){checkThat(pop(U)>=pop(V),"coset compression");counts.cosetFamilies++;return}rec(i+1,U,V);for(const C of cs[i])rec(i+1,U|C,V|cs[i][0])}rec(0,0n,0n);
 for(let b=0;b<(1<<ts.length);b++){let U=0n,n=0;for(let i=0;i<ts.length;i++)if(b>>i&1){U|=cs[i][0];n+=phi(ts[i])}checkThat(pop(U)>=n,"canonical exact order classes");counts.alignedEqualityChecks++}}
 function auditSupport(m,A,ts,cs,fibres,allLengths){const B=compress(m,A,fibres),s=pop(A),maxs=cs.map(C=>Math.max(...C.map(c=>pop(c&A))));counts.supports++;for(let i=0;i<ts.length;i++){checkThat(pop(B&cs[i][0])>=maxs[i],"box occupancy");counts.boxOccupancyChecks++}for(let k=1;k<=(allLengths?m:Math.min(m,12));k++){let I=ts.map((t,i)=>i).filter(i=>maxs[i]>=Math.min(k,ts[i]));let n=I.reduce((a,i)=>a+phi(ts[i]),0);let deficit=I.reduce((a,i)=>a+Math.min(phi(ts[i]),Math.max(0,ts[i]-k)),0);checkThat(n<=s+deficit,"order cell deficit");let J=I.filter(i=>!I.some(j=>j!==i&&ts[j]%ts[i]===0));let U=J.reduce((a,i)=>a|cs[i][0],0n);let loss=J.reduce((a,i)=>a+Math.max(0,ts[i]-k),0);checkThat(pop(U)<=s+loss,"maximal order deficit");counts.orderLengthChecks++;if(I.length){const Tmax=Math.max(...I.map(i=>ts[i]));checkThat(n*k<=s*ts.length*Math.max(k,Tmax),"density bound");counts.nearFullChecks++}}}
 for(let m=1;m<=15;m++){const ts=divs(m),cs=ts.map(t=>cosets(m,t)),f=compile(m);counts.moduliExhaustiveSupports++;for(let A=0;A<(1<<m);A++)auditSupport(m,BigInt(A),ts,cs,f,true)}
 let seed=0x711c05;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
 for(const m of [24,30,36,42,60,72,84,105,120,144,180,210]){const ts=divs(m),cs=ts.map(t=>cosets(m,t)),f=compile(m);for(let rep=0;rep<80;rep++){let k=1+rand(m),A=0n,D=[];for(let d=0;d<m;d++)if(rand(5)===0){D.push(d);let a=rand(m);for(let j=0;j<k;j++)A|=1n<<BigInt((a+j*d)%m)}let B=compress(m,A,f);for(const d of D){let t=m/gcd(d,m);checkThat(pop(B&cs[ts.indexOf(t)][0])>=Math.min(k,t),"actual cyclic AP box");counts.actualAPRows++}let deficit=0;for(const t of ts){let n=D.filter(d=>m/gcd(d,m)===t).length;deficit+=Math.min(n,Math.max(0,t-k))}checkThat(D.length<=pop(A)+deficit,"actual AP deficit");counts.actualAPFamilies++}}
 // Distinct directions alone do not suffice for arbitrary truncation.
 let bad=0n; for(let d=1;d<=5;d++) for(let j=0;j<1;j++) bad|=1n<<BigInt((2+j*d)%7); checkThat(pop(bad)===1 && 5>pop(bad),"five distinct directions can all have singleton support"); counts.negativeControls++;
 return counts
}
console.log(JSON.stringify(check(),null,2));

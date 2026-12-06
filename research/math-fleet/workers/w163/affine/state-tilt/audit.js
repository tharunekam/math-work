'use strict';
const audit = function audit(){
const assert=(x,m)=>{if(!x)throw Error(m)}, lines=[], edge=Array.from({length:8},()=>Array(8).fill(-1));
for(let a=1;a<8;a++)for(let b=a+1;b<8;b++)if(b<(a^b))lines.push([a,b,a^b]);
const planes=lines.map(([a,b,c],j)=>{[[a,b],[a,c],[b,c]].forEach(([x,y],i)=>edge[x][y]=edge[y][x]=3*j+i);let x=1;while([a,b,c].includes(x))x++;return [x,x^a,x^b,x^c]});
const pencils=Array.from({length:7},(_,i)=>lines.map((l,j)=>l.includes(i+1)?j:-1).filter(j=>j>=0)), masks=pencils.map(p=>p.reduce((x,j)=>x|(1<<j),0));
const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
const w=Array.from({length:5},(_,a)=>Array.from({length:5},(_,b)=>a+b<=4?500**(4-a-b)*479**a*470**b:0));
let mins=[[1n,1n],[1n,1n],[1n,1n],[1n,1n]],minState=[1n,1n],minHalf=8,tests=[0,0,0,0],out=[];
const maxRat=[0n,1n]; let maxWitness=null;
for(const t of [0,1,8]){
const prof=Array.from({length:7},()=>new Float64Array(512)),slice=new Float64Array(512*48),graphs=[];
for(let g=0;g<1<<21;g++){
let d1=0,d2=0,ok=true;
for(let j=0;j<7;j++){let d=pop(((g>>(3*j))&7)^((t>>j&1)?0:7));if(d===3){ok=false;break}if(d===1)d1|=1<<j;if(d===2)d2|=1<<j;}
if(!ok)continue;
const tri=(a,b,c)=>((g>>edge[a][b])^(g>>edge[a][c])^(g>>edge[b][c]))&1;
for(let j=0;j<7;j++){let [a,b,c,d]=planes[j],s=t>>j&1;if(tri(a,b,c)===s&&tri(a,b,d)===s&&tri(a,c,d)===s){ok=false;break}}
if(!ok)continue;
let keys=[];
for(let l=0;l<7;l++){let k=0;for(let i=0;i<3;i++)k|=((g>>(3*pencils[l][i]))&7)<<(3*i);keys.push(k);prof[l][k]+=w[pop(d1&~masks[l])][pop(d2&~masks[l])];}
let rw=w[pop(d1>>3)][pop(d2>>3)];
for(let b=0;b<3;b++){let s=0;for(let j=0;j<4;j++)s|=(g>>(9+3*j+b)&1)<<j;slice[keys[0]*48+16*b+s]+=rw;}
graphs.push([g,d1,d2,keys]);
}
assert(graphs.length===(t?321618:325311),"graph count");
let big=prof.map(p=>Array.from(p,x=>{assert(Number.isSafeInteger(x),"safe local integer");return BigInt(x)}));
let table=Array.from({length:8},()=>Array(8).fill(0n));
for(let [g,d1,d2,ks] of graphs){let a=pop(d1),b=pop(d2),j=1n;for(let l=0;l<7;l++)j*=big[l][ks[l]];
let den=500n**BigInt(4*(7-a-b))*479n**BigInt(4*a)*470n**BigInt(4*b);
assert(3n*j<=4n*2n**70n*den,"uniform ratio cap");
if(j>table[a][b])table[a][b]=j;
if(j*maxRat[1]>maxRat[0]*den){maxRat[0]=j;maxRat[1]=den;maxWitness=[t,g,a,b]}
}
for(let k=0;k<512;k++)if(prof[0][k])for(let b=0;b<3;b++){
let arr=Array.from(slice.slice(48*k+16*b,48*k+16*b+16),x=>{assert(Number.isSafeInteger(x),"safe slice integer");return BigInt(x)}),den=big[0][k];
assert(arr.reduce((x,y)=>x+y,0n)===den,"slice sum");
for(let n of arr)if(n&&n*minState[1]<minState[0]*den)minState=[n,den];
for(let a=0;a<4;a++)for(let v=0;v<2;v++)minHalf=Math.min(minHalf,arr.filter((n,s)=>n&&(s>>a&1)===v).length);
for(let a=0;a<4;a++)for(let mask=0;mask<16;mask++)if(!(mask>>a&1))for(let x=0;x<16;x++)if((x&mask)===x)for(let v=0;v<2;v++){let n=0n,d=0n;for(let s=0;s<16;s++)if((s&mask)===x){d+=arr[s];if((s>>a&1)===v)n+=arr[s]}if(!d)continue;let q=pop(mask);tests[q]++;if(n*mins[q][1]<mins[q][0]*d)mins[q]=[n,d];}
}
out.push({t,graphs:graphs.length,maxima:table.map(a=>a.map(String))});
}
const A=mins.slice(0,3).map(([n,d])=>[1000n*n/d,1000n]);
assert(minHalf>=6,"support");
let n=1n,d=1n;for(let [a,b] of A){n*=b**4n-2n*a*a*(b-a)*(b-a);d*=b**4n;}
const gcd=(a,b)=>b?gcd(b,a%b):a;let gg=gcd(n,d);n/=gg;d/=gg;
assert(1000n*n<895n*d,"cross bound "+A);
assert((4n*2n**70n)**(400n)*895n**700n < 3n**400n*1000n**700n*2n**28056n,"exact entropy bound");
return {types:out,tests,mins:mins.map(a=>a.map(String)),A:A.map(a=>a.map(String)),minState:minState.map(String),minHalf,maxRat:maxRat.map(String),maxWitness,cross:[String(n),String(d)],bound:"167/200"};
};
console.log(JSON.stringify(audit(),null,2));

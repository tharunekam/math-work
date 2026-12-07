'use strict';
function countShell(n,L,prefix=[]){
 const m=n-1,r=Math.floor((Math.sqrt(1+4*L)-1)/2),width=2*r+1,top=1<<(width-1),all=(1<<width)-1;let start=0;
 if(m<1||r>12||!Number.isSafeInteger(L)||L<0)throw Error('supported input range');
 for(let t=0;t<width;t++){const j=1-r+t;if(j<1||j>m)start|=1<<t;}
 let prev=new Map([[start*(L+1),1n]]);
 for(let i=1;i<=m;i++){const next=new Map();
  for(const [key,v]of prev){const used=Math.floor(key/(L+1)),e=key%(L+1);
   for(let j=Math.max(1,i-r);j<=Math.min(m,i+r);j++){if(i<=prefix.length&&prefix[i-1]!==j)continue;
    const delta=j-i,bit=1<<(r+delta),en=e+delta*delta;if((used&bit)||en>L)continue;
    const taken=used|bit;if(!(taken&1))continue;const nm=(taken>>1)|(i+r+1>m?top:0),nk=nm*(L+1)+en;
    next.set(nk,(next.get(nk)||0n)+v);
   }
  }prev=next;
 }return prev.get(all*(L+1)+L)||0n;
}
function brute(m,L,prefix=[]){
 const used=Array(m+1).fill(false);function rec(i,e){if(i>m)return BigInt(e===L);let s=0n;for(let j=1;j<=m;j++)if(!used[j]&&(i>prefix.length||j===prefix[i-1])&&e+(i-j)**2<=L){used[j]=true;s+=rec(i+1,e+(i-j)**2);used[j]=false;}return s;}return rec(1,0);
}
function run(){let tests=0;for(let m=1;m<=8;m++)for(const L of [0,2,4,6,12,20,32,34,38])for(const p of [[],[1],[3,2]]){if(countShell(m+1,L,p)!==brute(m,L,p))throw Error('brute mismatch '+[m,L,p]);tests++;}
const rows=[32,34,38].map(L=>{const n=47,total=countShell(n,L),r=Math.floor((Math.sqrt(1+4*L)-1)/2),singles=Array.from({length:r+1},(_,j)=>countShell(n,L,[j+1])),second3=Array.from({length:r+2},(_,j)=>countShell(n,L,[3,j+1]));
if(singles.reduce((x,y)=>x+y,0n)!==total||second3.reduce((x,y)=>x+y,0n)!==singles[2])throw Error('prefix partition');return {n,L,total:String(total),single:singles.map(String),secondAfter3:second3.map(String)};});return {tests,rows};}
module.exports={countShell,brute,run};if(typeof require==='function'&&require.main===module)console.log(JSON.stringify(run(),null,2));
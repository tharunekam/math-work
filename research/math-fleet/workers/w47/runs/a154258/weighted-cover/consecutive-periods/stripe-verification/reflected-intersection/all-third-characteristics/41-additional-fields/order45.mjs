import {readFileSync} from 'node:fs';
const d=JSON.parse(readFileSync('binary-masses.json','utf8'));
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}


function profile(p,k){const fs=fib(p,560);let maxTotal=0,maxColumn=0,maxThree=0,heavy=0,nonempty=0;for(const [h,g] of phases(k)){const a=Array.from({length:p},()=>new Map);for(let i=0;i<45;i++)for(let j=0;j<45;j++){const r=(fs[2*h+12*i]+fs[2*g+12*j]**2)%p,c=5*(i%5)+j%5,t=9*(i%9)+j%9,by=a[r];by.set(t,(by.get(t)??0)|(1<<c));}for(const v of a){const col=Array(25).fill(0);for(const row of v.values())for(let i=0;i<25;i++)col[i]+=row>>i&1;col.sort((a,b)=>b-a);maxColumn=Math.max(maxColumn,col[0]);maxThree=Math.max(maxThree,col[0]+col[1]+col[2]);heavy=Math.max(heavy,[...v.values()].filter(t=>(t&(t-1))!==0).length);nonempty=Math.max(nonempty,v.size);maxTotal=Math.max(maxTotal,col.reduce((a,b)=>a+b));}}return {k,maxTotal,maxColumn,maxThree,heavy,nonempty};}

function verifyMass(k,db){
 const L=[],F=[3,7,23,41].map(p=>fib(p,160));
 for(const [h,g] of phases(k))for(let a=0;a<2;a++)for(let b=0;b<2;b++){
  const m=new Uint32Array(41),raw=[];for(let i=a;i<10;i+=2)for(let j=b;j<10;j+=2)m[(F[3][2*h+12*i]+F[3][2*g+12*j]**2)%41]|=1<<(5*(i%5)+j%5);
  for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(F[z][2*h+12*i]+F[z][2*g+12*j]**2)%p));
  const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);L.push({m,low});}
 const S=1n<<60n;let strong=S,weak=S;for(let r=0;r<41;r++)for(let s=0;s<483;s++){let u=0,w=0,m=0;for(const l of L){let c=pc(l.m[r]);if(c>3)u+=l.low[s];else m+=!!l.low[s];if(c>2)w+=l.low[s];}
  const beta=BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*S/4096n,st=beta-BigInt(u)*S/256n-BigInt(Math.max(32,m))*S/1024n,lo=beta-BigInt(w)*S/256n;if(st<strong)strong=st;if(lo<weak)weak=lo;}
 if(strong<=0n||weak<=0n)throw Error('binary');return [String(strong),String(weak)];
}
const out={profiles:[],binary:[verifyMass(0,d),verifyMass(1,d)]};for(const p of [271,811])for(const k of [0,1]){const r=profile(p,k);if(r.maxThree>9||r.heavy>18)throw Error('column or rows');out.profiles.push([p,r]);}console.log(JSON.stringify(out));

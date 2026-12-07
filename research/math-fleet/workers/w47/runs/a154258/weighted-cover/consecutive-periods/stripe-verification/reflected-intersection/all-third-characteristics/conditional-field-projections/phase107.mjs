import {readFileSync,writeFileSync} from 'node:fs';
const db=JSON.parse(readFileSync('binary-masses.json','utf8')),base=JSON.parse(readFileSync('ter/coupled-ternary-towers.json','utf8')),raw=base.joint.cells.map(row=>row[0]),Pleft=107,Pmixed=181;
const cc=readFileSync('complement107.ndjson','utf8').trim().split(/\n/).map(JSON.parse);if(cc.length!==16)throw Error('complement phase count');const comp=Object.fromEntries(cc.map(([h,g,rows])=>[6*h+g,Object.fromEntries(rows.map(([m,low])=>[m,low]))]));
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const fLeft=fib(Pleft,132),fMixed=fib(Pmixed,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:Pmixed},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(fMixed[2*h+12*i]+fMixed[2*g+12*j]**2)%Pmixed][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
 R.push(tab);for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const m=new Uint32Array(Pleft);for(let i=a;i<6;i+=2)for(let j=b;j<6;j+=2)m[(fLeft[2*h+12*i]+fLeft[2*g+12*j]**2)%Pleft]|=1<<(3*(i%3)+j%3);
 const raw=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(fs[z][2*h+12*i]+fs[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:55},(_,w)=>{let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(fs[z+3][2*h+12*i]+fs[z+3][2*g+12*j]**2)%p!==w%p))mask|=1<<(5*i+j);return mask;});
 labels.push({h,g,m,low,W,phase:R.length-1});}
 }return {R,labels};}

function full107(k,db,raw){
 const {labels}=grids(k),scale=65536,B=Array.from({length:483},(_,s)=>Number((BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*(1n<<60n)/4096n)>>44n));
 const F=[17,19].map(p=>fib(p,70)),extra=labels.map(l=>[17,19].map((p,z)=>{const m=new Uint16Array(p);for(let i=0;i<3;i++)for(let j=0;j<3;j++)m[(F[z][2*l.h+12*i]+F[z][2*l.g+12*j]**2)%p]|=1<<(3*i+j);return m;}));
 const hist=Array.from({length:483},()=>new Uint32Array(107)),worst=[0],pending=[],global=[0],orders=new Map;
 const ph=labels.map(l=>{const n=(l.g%3===0?1051250311061909060391n:941318067742583150103n)+BigInt(raw[6*l.h+l.g]-2681)*(1n<<72n)/6561n;return Number(n*9n*65536n/(1n<<72n))/65536;});
 function rank(r,a,b){return labels.map((l,j)=>{const masked=a<0?l.m[r]:l.m[r]&~(extra[j][0][a]|extra[j][1][b]);let cost=Math.min(scale,Math.ceil(pc(masked)*scale/ph[j]));if(k===1&&(r===65||r===84)&&l.m[r]){const t=comp[6*l.h+l.g][l.m[r]];if(t===undefined)throw Error('missing complement');const X=(1n<<72n);const c=941318067742583150103n*6561n+BigInt(t-2681)*X;if(c>0n){const u=BigInt(pc(masked))*6561n*X,den=u+9n*c;if(den>0n)cost=Math.min(cost,Number((u*65536n+den-1n)/den));}}return [cost,j];}).filter(x=>x[0]).sort((x,y)=>y[0]-x[0]);}
 function average(arr,s){let tot=0,left=B[s];for(const [v,j] of arr){const t=Math.min(left,labels[j].low[s]*256);left-=t;tot+=v*t;if(!left)break;}return Math.ceil(tot/B[s]);}
 for(let r=0;r<107;r++){const initial=rank(r,-1,-1),open=[];for(let s=0;s<483;s++){const h=average(initial,s);hist[s][r]=h;if(h>global[0])global.splice(0,global.length,h,r,s);if(h>=49152)open.push(s);}
  if(!open.length)continue;for(const s of open)hist[s][r]=0;
  for(let a=0;a<17;a++)for(let b=0;b<19;b++){const arr=rank(r,a,b);for(const s of open){const h=average(arr,s);if(h>hist[s][r])hist[s][r]=h;if(h>=49152)pending.push([r,a,b,s,h]);}}
 }
 let best=[0];for(let s=0;s<483;s++)for(let r=0;r<107;r++)if(hist[s][r]>best[0])best=[hist[s][r],r,s];
 return {global,best,pending,hist:hist.map(x=>Array.from(x))};
}
const rs=[0,1].map(k=>full107(k,db,raw));if(rs.some(x=>x.best[0]>=49152)||rs.some(x=>x.pending.length))throw Error('three-quarter cutoff');writeFileSync('phase107.json',JSON.stringify(rs.map(v=>v.hist.map(row=>{const m=new Map;for(const q of row)if(q>8192)m.set(q,(m.get(q)??0)+1);return [...m].map(([q,n])=>[String(BigInt(q)<<44n),n]);}))));console.log(JSON.stringify(rs.map(x=>[x.best,x.pending.length])));

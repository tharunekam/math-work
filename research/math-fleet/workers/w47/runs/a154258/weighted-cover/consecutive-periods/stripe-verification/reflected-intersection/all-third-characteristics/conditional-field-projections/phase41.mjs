import {readFileSync,writeFileSync} from 'node:fs';
const Pleft=41,Pmixed=181,db=JSON.parse(readFileSync('binary-masses.json','utf8')),low=JSON.parse(readFileSync('mod55.json','utf8')).flatMap(x=>x.low);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function grids(k){const fLeft=fib(Pleft,132),fMixed=fib(Pmixed,193),fs=[3,7,23,5,11,17,19].map(p=>fib(p,61)),labels=[],R=[];
 for(const [h,g] of phases(k)){const tab=Array.from({length:Pmixed},()=>new Uint32Array(9));
 for(let i=0;i<15;i++)for(let j=0;j<15;j++)tab[(fMixed[2*h+12*i]+fMixed[2*g+12*j]**2)%Pmixed][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);
 R.push(tab);for(let a=0;a<2;a++)for(let b=0;b<2;b++){
 const m=new Uint32Array(Pleft);for(let i=a;i<10;i+=2)for(let j=b;j<10;j++)if((j&1)===b)m[(fLeft[2*h+12*i]+fLeft[2*g+12*j]**2)%Pleft]|=1<<(5*(i%5)+j%5);
 const raw=[];for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)raw.push([3,7,23].map((p,z)=>(fs[z][2*h+12*i]+fs[z][2*g+12*j]**2)%p));
 const low=Array.from({length:483},(_,s)=>raw.filter(t=>t[0]!==s%3&&t[1]!==Math.floor(s/3)%7&&t[2]!==Math.floor(s/21)).length);
 const W=Array.from({length:55},(_,w)=>{let mask=0;for(let i=0;i<5;i++)for(let j=0;j<5;j++)if([5,11].every((p,z)=>(fs[z+3][2*h+12*i]+fs[z+3][2*g+12*j]**2)%p!==w%p))mask|=1<<(5*i+j);return mask;});
 labels.push({h,g,m,low,W,phase:R.length-1});}
 }return {R,labels};}

function refined41(k,db,t55){
 const {labels}=grids(k),scale=65536;const B=Array.from({length:483},(_,s)=>Number((BigInt(db.survival[k])+BigInt(db.prefix[k][s]-1112)*(1n<<60n)/4096n)>>44n));
 const hist=Array.from({length:483},()=>new Uint32Array(41)),worst=[0,-1,-1,-1];let tests=0;
 for(let r=0;r<41;r++)for(let w=0;w<55;w++){
   const ranked=labels.map((lab,i)=>{const lower=BigInt(t55[(6*lab.h+lab.g)*55+w]-5286)*(1n<<72n)+945152969694934163780n*15625n;const den=Number(lower*25n*65536n/(15625n*(1n<<72n)))/65536;if(den<5)throw Error('absolute lower');const bits=pc(lab.m[r]&lab.W[w]);let out=Math.min(scale,Math.ceil(bits*scale/den));
 if(k===1&&r===24&&w===34&&Math.floor(i%4/2)===0&&(lab.h===1||lab.h===5)&&(lab.g===1||lab.g===5)){
  const full=1n<<72n,comp=945152969694934163780n*15625n+BigInt((lab.h===1?2458:2536)-5286)*full;
  if(comp<=0n)throw Error('complement mass');
  const up=BigInt(bits)*15625n*full,bot=up+25n*comp;
  out=Math.min(out,Number((up*BigInt(scale)+bot-1n)/bot));
 }
 return [out,i];}).filter(x=>x[0]>0).sort((a,b)=>b[0]-a[0]);
   for(let s=0;s<483;s++){let rem=B[s],tot=0;for(const [cost,j] of ranked){const take=Math.min(rem,labels[j].low[s]*256);rem-=take;tot+=cost*take;if(!rem)break;}
    const price=Math.ceil(tot/B[s]);if(price>hist[s][r])hist[s][r]=price;if(price>worst[0])worst.splice(0,4,price,r,w,s);tests++;}
 }
 return {worst,tests,hist:hist.map(row=>Array.from(row))};
}
const cmp=readFileSync('complement41.ndjson','utf8').trim().split(/\n/).map(JSON.parse);if(cmp.length!==4||cmp.some((v,i)=>v.h!==[1,1,5,5][i]||v.g!==[1,5,1,5][i]||v.low[0]!==[2458,2458,2536,2536][i]))throw Error('complement floors');{const {labels}=grids(1);for(let j=0;j<64;j++)if(labels[j].m[24]!==labels[j^1].m[24])throw Error('binary square labels');}
const rs=[0,1].map(k=>refined41(k,db,low));writeFileSync('phase41.json',JSON.stringify(rs.map(v=>v.hist.map(row=>{const m=new Map;for(const q of row)if(q>8192)m.set(q,(m.get(q)??0)+1);return [...m].map(([q,n])=>[String(BigInt(q)<<44n),n]);}))));console.log(JSON.stringify(rs.map(x=>[x.worst,x.tests])));

import {readFileSync} from 'node:fs';
const data=JSON.parse(readFileSync('binary-masses.json','utf8')),t55=readFileSync('mod55-supports.txt','utf8').trim().split(/\s+/).map(Number);
function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}
function quinaryEdge(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(tAllowed>>a&1)for(let b=0;b<a;b++)if(tAllowed>>b&1){if(pc((mat[a]|mat[b]|row)&allowed)<=maxHit)continue;
 if(bad[a]&bad[b])return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function ternaryEdge(mat,row,maxHit,allowed=33554431,tAllowed=511){
 const sz=3-pc(row);if(sz<2)return false;const available=511&~row;const bad=new Uint16Array(9);
 for(let a=0;a<9;a++)if(available>>a&1)for(let b=0;b<a;b++)if(available>>b&1){if(pc((mat[a]|mat[b])&allowed)<=maxHit)continue;
 if(sz===2||(bad[a]&bad[b]))return false;bad[a]|=1<<b;bad[b]|=1<<a;}
 return true;
}
function ternarySafe(mat,row,maxHit,allowed=33554431){
 if(pc(row)>1)return false;
 let bad=0;for(let y=0;y<25;y++)if(allowed>>y&1){let m=row;for(let d=0;d<9;d++)if(mat[d]>>y&1)m|=1<<d;
 if(pc(m)>1)bad++;}
 return bad <= maxHit+2;
}

function build(k){
 const phases0=phases(k),base=[3,7,23,5,11].map(p=>fib(p,61));const data=[];
 for(const [h,g] of phases0){
  function matrix(p){const f=fib(p,193),rows=Array.from({length:p},()=>new Uint32Array(9));for(let i=0;i<15;i++)for(let j=0;j<15;j++)rows[(f[2*h+12*i]+f[2*g+12*j]**2)%p][3*(i%3)+j%3]|=1<<(5*(i%5)+j%5);return rows;}
  const low=Array.from({length:483},(_,s)=>{let z=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)if([3,7,23].every((p,a)=>(base[a][2*h+12*i]+base[a][2*g+12*j]**2)%p!==[s%3,Math.floor(s/3)%7,Math.floor(s/21)][a]))z++;return z;});
  const byLabel=Array.from({length:483},(_,s)=>{let c=0;for(let a=0;a<2;a++)for(let b=0;b<2;b++){let z=0;for(let i=a;i<4;i+=2)for(let j=b;j<4;j+=2)if([3,7,23].every((p,t)=>(base[t][2*h+12*i]+base[t][2*g+12*j]**2)%p!==[s%3,Math.floor(s/3)%7,Math.floor(s/21)][t]))z++;c+=z>0;}return c;});
  const W=Array.from({length:55},(_,w)=>{let v=0;for(let u=0;u<5;u++)for(let t=0;t<5;t++)if([5,11].every((p,a)=>(base[a+3][2*h+12*u]+base[a+3][2*g+12*t]**2)%p!==w%p))v|=1<<(5*u+t);return v;});
  data.push({h,g,L:matrix(181),R:matrix(541),low,byLabel,W});
 }return data;
}
function stage(k,data,t55){
 const phases0=build(k),S=1n<<60n,signature=new Map,rectOpen=[],nineOpen=[];let both=0;
 function deficits(flags){if(signature.has(flags))return signature.get(flags);const a=[];
  for(let s=0;s<483;s++){let m=0,used=0;for(let j=0;j<16;j++)if(flags>>j&1)used+=phases0[j].low[s];else m+=phases0[j].byLabel[s];
   const beta=BigInt(data.survival[k])+BigInt(data.prefix[k][s]-1112)*S/4096n;const live=beta-BigInt(used)*S/256n;
   if(live<=BigInt(Math.max(32,m))*S/1024n)a.push([s,used,m,String(live)]);
  }signature.set(flags,a);return a;}
 const temp=new Uint32Array(9);
 let rectCount=0,nineCount=0;
 for(let x=0;x<181;x++)for(let y=0;y<541;y++){
  let br=0,b9=0;for(let j=0;j<16;j++){const v=phases0[j];for(let u=0;u<9;u++)temp[u]=v.L[x][u]|v.R[y][u];
   if(!quinaryEdge(temp,0,3))br|=1<<j;if(!ternarySafe(temp,0,3))b9|=1<<j;}
  const ur=deficits(br),u9=deficits(b9);if(ur.length){rectOpen.push([x,y,ur.map(z=>z[0])]);rectCount+=ur.length;}
  if(u9.length){nineOpen.push([x,y,u9.map(z=>z[0])]);nineCount+=u9.length;}
 }
 const refined=[[],[]],counts=[[0,0],[0,0]];
 for(const [type,open] of [[0,rectOpen],[1,nineOpen]])for(const [x,y,sigs] of open)for(let w=0;w<55;w++){let flags=0;
  for(let l=0;l<16;l++){const t=phases0[l];for(let u=0;u<9;u++)temp[u]=t.L[x][u]|t.R[y][u];const allowed=t.W[w],cut=t55[(6*t.h+t.g)*55+w]-3;
   if(!(type===0?quinaryEdge(temp,0,cut,allowed):ternarySafe(temp,0,cut,allowed)))flags|=1<<l;}
  const fail=new Map(deficits(flags).map(t=>[t[0],t]));counts[type][0]+=sigs.length;
  for(const s of sigs)if(fail.has(s)){refined[type].push([x,y,w,flags,fail.get(s)]);}else counts[type][1]++;
 }
 return {total:181*541*483,coarse:[rectCount,nineCount],counts,open:refined,distinctFlags:signature.size};
}
const ans=[];for(let k=0;k<2;k++){const q=stage(k,data,t55);if(q.total!==181*541*483||q.open.some(v=>v.length)||q.counts.some(([a,b],i)=>a!==b||a!==55*q.coarse[i]))throw Error('incomplete parity '+k);ans.push(q);}console.log(JSON.stringify(ans));
